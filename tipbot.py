"""
    Developed by @vsnation(t.me/vsnation)
    Email: vsnation.v@gmail.com
    If you'll need the support use the contacts ^(above)!
"""
import json
import logging
import os
import threading
import random
from contextlib import contextmanager
import pyqrcode
import schedule
import re
from PIL import Image, ImageFont, ImageDraw
import matplotlib.pyplot as plt
import datetime
import time
from decimal import Decimal, ROUND_DOWN
from pymongo import MongoClient, ReturnDocument
from pymongo.errors import ConfigurationError, OperationFailure, DuplicateKeyError
from telegram import Bot, InlineKeyboardMarkup, InlineKeyboardButton
import uuid
from api.firo_wallet_api import FiroWalletAPI

plt.style.use('seaborn-whitegrid')

logger = logging.getLogger(__name__)
logger.setLevel(logging.INFO)
formatter = logging.Formatter('%(asctime)s - %(levelname)s - %(message)s')
handler = logging.StreamHandler()
handler.setFormatter(formatter)
logger.addHandler(handler)

AV_FEE = Decimal('0.002')
PENDING_WITHDRAWAL_FALLBACK_FILE = "pending_withdrawals.jsonl"
PENDING_WITHDRAWAL_FALLBACK_LOCK_FILE = "pending_withdrawals.jsonl.lock"
PENDING_WITHDRAWAL_FALLBACK_LOCK = threading.Lock()
TIP_TRANSFER_LEASE_SECONDS = 45
PENDING_WITHDRAWAL_STALE_SECONDS = 3600
WITHDRAW_MATCH_EPSILON = Decimal('0.00000002')
WITHDRAW_RECON_PAGE_SIZE = 500
WITHDRAW_RECON_MAX_PAGES = 200
WITHDRAW_RECON_HISTORY_BUFFER_SECONDS = 600
PENDING_WITHDRAWAL_NO_MATCH_TIMEOUT_SECONDS = 10800
PENDING_WITHDRAWAL_AMBIGUOUS_TIMEOUT_SECONDS = 21600
PENDING_WITHDRAWAL_UNCONFIRMED_SOFT_TIMEOUT_SECONDS = 21600
PENDING_WITHDRAWAL_UNCONFIRMED_HARD_TIMEOUT_SECONDS = 259200
PENDING_WITHDRAWAL_MISSING_TIMEOUT_SECONDS = 21600

try:
    import fcntl
except ImportError:
    fcntl = None


def to_decimal(value):
    """Convert a value to Decimal with 8 decimal places for FIRO precision."""
    return Decimal(str(value)).quantize(Decimal('0.00000001'), rounding=ROUND_DOWN)


def decimal_to_store(value):
    """Convert Decimal to float for MongoDB storage (backward compatible)."""
    return float(to_decimal(value))


class InsufficientBalanceError(Exception):
    """Raised when a guarded balance update fails due to insufficient funds."""


class TipTransferInProgressError(Exception):
    """Raised when durable non-transaction tip transfer has not reached terminal state yet."""


def is_transaction_topology_error(exc):
    """Return True when Mongo transactions are unsupported for the current topology."""
    text = str(exc).lower()
    return "replica set member or mongos" in text or "transaction numbers are only allowed" in text

with open('services.json') as conf_file:
    conf = json.load(conf_file)
    connectionString = conf['mongo']['connectionString']
    bot_token = conf['telegram_bot']['bot_token']
    httpprovider = conf['httpprovider']
    dictionary = conf['dictionary']
    LOG_CHANNEL = conf['log_ch']

SATS_IN_BTC = Decimal('1e8')

wallet_api = FiroWalletAPI(httpprovider)

point_to_pixels = 1.33
bold = ImageFont.truetype(font="fonts/ProximaNova-Bold.ttf", size=int(18 * point_to_pixels))
regular = ImageFont.truetype(font="fonts/ProximaNova-Regular.ttf", size=int(18 * point_to_pixels))
bold_high = ImageFont.truetype(font="fonts/ProximaNova-Bold.ttf", size=int(26 * point_to_pixels))

WELCOME_MESSAGE = """
<b>Welcome to the Firo telegram tip bot!</b> 
"""


class TipBot:
    def __init__(self, wallet_api):
        # INIT
        self.bot = Bot(bot_token)
        self.wallet_api = wallet_api
        # Firo Butler Initialization
        self.client = MongoClient(connectionString)
        self._transactions_supported = None
        self.tip_worker_id = f"{os.getpid()}-{uuid.uuid4()}"
        self.tip_transfer_locks = {}
        self.tip_transfer_locks_guard = threading.Lock()
        db = self.client.get_default_database()
        self.col_captcha = db['captcha']
        self.col_commands_history = db['commands_history']
        self.col_users = db['users']
        self.col_senders = db['senders']
        self.col_tip_logs = db['tip_logs']
        self.col_envelopes = db['envelopes']
        self.col_txs = db['txs']
        self.ensure_indexes()
        self.get_wallet_balance()
        self.update_balance()
        self.reconcile_pending_tips()

        self.message, self.text, self._is_video, self.message_text, \
            self.first_name, self.username, self.user_id, self.firo_address, \
            self.balance_in_firo, self.locked_in_firo, self.is_withdraw, self.balance_in_groth, \
            self._is_verified, self.group_id, self.group_username = \
            None, None, None, None, None, None, None, None, None, None, None, None, None, None, None

        self.wallet_api.automintunspent()
        schedule.every(60).seconds.do(self.update_balance)
        schedule.every(60).seconds.do(self.reconcile_pending_tips)
        schedule.every(300).seconds.do(self.wallet_api.automintunspent)
        threading.Thread(target=self.pending_tasks).start()

        self.new_message = None

        while True:
            try:
                self._is_user_in_db = None
                # get chat updates
                new_messages = self.wait_new_message()
                self.processing_messages(new_messages)
            except Exception as exc:
                logger.error(exc, exc_info=True)

    def ensure_indexes(self):
        # Hard guarantees for cross-process idempotency of tx processing.
        try:
            self.col_txs.create_index(
                [("txId", 1), ("type", 1)],
                unique=True,
                name="txId_type_unique"
            )
            self.col_senders.create_index(
                [("txId", 1), ("user_id", 1)],
                unique=True,
                name="txId_user_unique"
            )
        except Exception as exc:
            logger.error("Failed to create required Mongo indexes", exc_info=True)
            raise RuntimeError("Required Mongo indexes are missing") from exc

    def pending_tasks(self):
        while True:
            schedule.run_pending()
            time.sleep(5)

    def processing_messages(self, new_messages):
        for self.new_message in new_messages:
            try:
                time.sleep(0.5)
                self.message = self.new_message.message \
                    if self.new_message.message is not None \
                    else self.new_message.callback_query.message
                self.text, self._is_video = self.get_action(self.new_message)
                self.message_text = str(self.text).lower()
                # init user data
                self.first_name = self.new_message.effective_user.first_name
                self.username = self.new_message.effective_user.username
                self.user_id = int(self.new_message.effective_user.id)

                self.firo_address, self.balance_in_firo, self.locked_in_firo, self.is_withdraw = self.get_user_data()
                self.balance_in_groth = to_decimal(self.balance_in_firo) * SATS_IN_BTC if self.balance_in_firo is not None else Decimal('0')

                try:
                    self._is_verified = self.col_users.find_one({"_id": self.user_id})['IsVerified']
                    self._is_user_in_db = self._is_verified
                except Exception as exc:
                    logger.error(exc, exc_info=True)
                    self._is_verified = True
                    self._is_user_in_db = False

                logger.info("User: %s (%s) - %s", self.username, self.user_id, self.message_text)
                self.group_id = self.message.chat.id
                self.group_username = self.get_group_username()

                split = self.text.split(' ')
                if len(split) > 1:
                    args = split[1:]
                else:
                    args = None

                # Check if user changed his username
                self.check_username_on_change()
                self.action_processing(str(split[0]).lower(), args)
                # self.check_group_msg()
            except Exception as exc:
                logger.error(exc, exc_info=True)

    def send_to_logs(self, text):
        try:
            self.bot.send_message(
                LOG_CHANNEL,
                text,
                parse_mode='HTML'
            )
        except Exception as exc:
            logger.error(exc, exc_info=True)

    def get_group_username(self):
        """
            Get group username
        """
        try:
            return str(self.message.chat.username)
        except Exception:
            return str(self.message.chat.id)

    def get_user_username(self):
        """
                Get User username
        """
        try:
            return str(self.message.from_user.username)
        except Exception:
            return None

    def wait_new_message(self):
        while True:
            updates = self.bot.get_updates(allowed_updates=["message", "callback_query"])
            if len(updates) > 0:
                break
        update = updates[-1]
        self.bot.get_updates(offset=update["update_id"] + 1, allowed_updates=["message", "callback_query"])
        return updates

    @staticmethod
    def get_action(message):
        _is_document = False
        menu_option = None

        if message['message'] is not None:
            menu_option = message['message']['text']
            _is_document = message['message']['document'] is not None
            if 'mp4' in str(message['message']['document']):
                _is_document = False

        elif message["callback_query"] != 0:
            menu_option = message["callback_query"]["data"]

        return str(menu_option), _is_document

    def action_processing(self, cmd, args):
        """
            Check each user actions
        """
        # ***** Tip bot section begin *****
        if cmd.startswith("/tip") or cmd.startswith("/atip"):
            if not self._is_user_in_db:
                self.send_message(self.group_id,
                                  f'<a href="tg://user?id={self.user_id}">{self.first_name}</a>, <a href="https://t.me/firo_tipbot?start=1"><a href="https://t.me/firo_tipbot?start=1">start the bot</a></a>to receive tips!',
                                  parse_mode='HTML')
                return
            try:
                if args is not None and len(args) >= 1:
                    if cmd.startswith("/atip"):
                        _type = "anonymous"
                    else:
                        _type = None

                    if self.message.reply_to_message is not None:
                        comment = " ".join(args[1:]) if len(args) > 1 else ""
                        args = args[0:1]
                        self.tip_in_the_chat(_type=_type, comment=comment, *args)
                    else:
                        comment = " ".join(args[2:]) if len(args) > 2 else ""
                        args = args[0:2]
                        self.tip_user(_type=_type, comment=comment, *args)
                else:
                    self.incorrect_parametrs_image()
                    self.send_message(
                        self.user_id,
                        dictionary['tip_help'],
                        parse_mode='HTML'
                    )
            except Exception as exc:
                logger.error(exc, exc_info=True)
                self.incorrect_parametrs_image()
                self.send_message(
                    self.user_id,
                    dictionary['tip_help'],
                    parse_mode='HTML'
                )


        elif cmd.startswith("/envelope"):
            try:
                self.bot.delete_message(self.group_id, self.message.message_id)
            except Exception:
                pass

            if self.message.chat['type'] == 'private':
                self.send_message(
                    self.user_id,
                    "<b>You can use this cmd only in the group</b>",
                    parse_mode="HTML"
                )
                return

            if not self._is_user_in_db:
                self.send_message(self.group_id,
                                  f'<a href="tg://user?id={self.user_id}">{self.first_name}</a>, <a href="https://t.me/firo_tipbot?start=1">start the bot</a> to receive tips!',
                                  parse_mode="HTML", disable_web_page_preview=True)
                return

            try:
                if args is not None and len(args) == 1:
                    self.create_red_envelope(*args)
                else:
                    self.incorrect_parametrs_image()
            except Exception as exc:
                logger.error(exc, exc_info=True)
                self.incorrect_parametrs_image()


        elif cmd.startswith("catch_envelope|"):
            if not self._is_user_in_db:
                self.send_message(self.group_id,
                                  f'<a href="tg://user?id={self.user_id}">{self.first_name}</a>, <a href="https://t.me/firo_tipbot?start=1">start the bot</a> to receive tips!',
                                  parse_mode="HTML", disable_web_page_preview=True)
                return

            try:
                envelope_id = cmd.split("|")[1]
                self.catch_envelope(envelope_id)
            except Exception as exc:
                logger.error(exc, exc_info=True)
                self.incorrect_parametrs_image()



        elif cmd.startswith("/balance"):
            if not self._is_user_in_db:
                self.send_message(self.group_id,
                                  f'<a href="tg://user?id={self.user_id}">{self.first_name}</a>, <a href="https://t.me/firo_tipbot?start=1">start the bot</a> to receive tips!',
                                  parse_mode="HTML", disable_web_page_preview=True)
                return
            self.send_message(
                self.user_id,
                dictionary['balance'] % "{0:.8f}".format(float(self.balance_in_firo)),
                parse_mode='HTML'
            )

        elif cmd.startswith("/withdraw"):
            try:
                if not self._is_user_in_db:
                    self.send_message(self.group_id,
                                      f'<a href="tg://user?id={self.user_id}">{self.first_name}</a>, <a href="https://t.me/firo_tipbot?start=1">start the bot</a> to receive tips!',
                                      parse_mode="HTML", disable_web_page_preview=True)
                    return
                if args is not None and len(args) == 2:
                    self.withdraw_coins(*args)
                else:
                    self.incorrect_parametrs_image()
            except Exception as exc:
                logger.error(exc, exc_info=True)

        elif cmd.startswith("/deposit"):
            if not self._is_user_in_db:
                self.send_message(self.group_id,
                                  f'<a href="tg://user?id={self.user_id}">{self.first_name}</a>, <a href="https://t.me/firo_tipbot?start=1">start the bot</a> to receive tips!',
                                  parse_mode="HTML", disable_web_page_preview=True)
                return
            self.send_message(
                self.user_id,
                dictionary['deposit'] % self.firo_address[0],
                parse_mode='HTML'
            )
            self.create_qr_code()

        elif cmd.startswith("/help"):
            bot_msg = self.send_message(
                self.user_id,
                dictionary['help'],
                parse_mode='HTML',
                disable_web_page_preview=True
            )

        # ***** Tip bot section end *****
        # ***** Verification section begin *****
        elif cmd.startswith("/start"):
            self.auth_user()

    def check_username_on_change(self):
        """
            Check username on change in the bot
        """
        _is_username_in_db = self.col_users.find_one(
            {"username": self.username}) is not None \
            if self.username is not None \
            else True
        if not _is_username_in_db:
            self.col_users.update_one(
                {
                    "_id": self.user_id
                },
                {
                    "$set":
                        {
                            "username": self.username
                        }
                }
            )

        _is_first_name_in_db = self.col_users.find_one(
            {"first_name": self.first_name}) is not None if self.first_name is not None else True
        if not _is_first_name_in_db:
            self.col_users.update_one(
                {
                    "_id": self.user_id
                },
                {
                    "$set":
                        {
                            "first_name": self.first_name
                        }
                }
            )

    def get_wallet_balance(self):
        try:
            r = self.wallet_api.listsparkmints()
            result = sum([_x['amount'] for _x in r['result'] if not _x['isUsed']])
            logger.info("Current Balance: %s FIRO", to_decimal(result) / SATS_IN_BTC)
        except Exception as exc:
            logger.error(exc, exc_info=True)

    def update_balance(self):
        """
            Update user's balance using transactions history.
            Uses atomic operations to prevent double-crediting deposits
            or double-processing withdrawals.
        """
        logger.info("Handle TXs")
        unused_mints = []
        mints = wallet_api.listsparkmints()

        for mnt in mints['result']:
            if not mnt['isUsed']:
                unused_mints.append(mnt)
        response = self.wallet_api.get_txs_list()

        for _tx in response['result']:
            if _tx.get('category') == 'receive':
                if self.col_txs.find_one({"txId": _tx['txid'], "type": "deposit"}, {"_id": 1}) is not None:
                    continue
            elif _tx.get('category') == 'spend':
                withdraw_record_exists = self.col_txs.find_one(
                    {"txId": _tx['txid'], "type": "withdraw"},
                    {"_id": 1}
                ) is not None
                if withdraw_record_exists:
                    stuck_user_exists = self.col_users.find_one(
                        {"IsWithdraw": True, "PendingWithdraw.txId": _tx['txid']},
                        {"_id": 1}
                    ) is not None
                    if not stuck_user_exists:
                        continue

            for unused_mnt in unused_mints:
                try:
                    if unused_mnt['txid'] == _tx['txid']:
                        sparkcoin_addr = wallet_api.get_spark_coin_address(unused_mnt['txid'])

                        # --- Check deposit txs ---
                        _user_receiver = self.col_users.find_one(
                            {"Address": sparkcoin_addr[0]['address']}
                        )

                        _is_tx_exist_deposit = self.col_txs.find_one(
                            {"txId": _tx['txid'], "type": "deposit"}
                        ) is not None
                        if _user_receiver is not None and \
                                not _is_tx_exist_deposit and \
                                _tx['confirmations'] >= 2 and _tx['category'] == 'receive':

                            value_in_coins = to_decimal(_tx['amount'])
                            _id = str(uuid.uuid4())
                            # Insert tx record first to claim it (prevents double-credit)
                            self.col_txs.insert_one({
                                '_id': _id,
                                'txId': _tx['txid'],
                                **_tx,
                                'type': "deposit",
                                'timestamp': datetime.datetime.now()
                            })
                            # Use $inc for atomic balance update
                            self.col_users.update_one(
                                {"_id": _user_receiver['_id']},
                                {"$inc": {"Balance": decimal_to_store(value_in_coins)}}
                            )
                            self.create_receive_tips_image(
                                _user_receiver['_id'],
                                "{0:.8f}".format(value_in_coins),
                                "Deposit")

                            logger.info("*Deposit Success* Address %s recharged %s FIRO",
                                        sparkcoin_addr[0]['address'], value_in_coins)
                            continue

                        # --- Check withdraw txs ---
                        _is_tx_exist_withdraw = self.col_txs.find_one(
                            {"txId": _tx['txid'], "type": "withdraw"}
                        ) is not None

                        pending_sender = self.col_senders.find_one(
                            {"txId": _tx['txid'], "status": "pending"}
                        )
                        pending_withdraw = None
                        pending_user_profile = None
                        if not pending_sender:
                            pending_withdraw = self.col_txs.find_one(
                                {"txId": _tx['txid'], "type": "withdraw_pending", "status": "pending"}
                            )
                            if not pending_withdraw:
                                pending_withdraw = self.find_pending_withdrawal_fallback(_tx['txid'])
                            if not pending_withdraw:
                                pending_user_profile = self.col_users.find_one(
                                    {"IsWithdraw": True, "PendingWithdraw.txId": _tx['txid']},
                                    {"_id": 1}
                                )
                            if not pending_user_profile and not pending_withdraw:
                                pending_user_profile = self.find_untracked_pending_withdraw_user(_tx)
                                if pending_user_profile is not None:
                                    self.col_users.update_one(
                                        {
                                            "_id": pending_user_profile["_id"],
                                            "IsWithdraw": True
                                        },
                                        {
                                            "$set": {
                                                "PendingWithdraw.txId": _tx['txid'],
                                                "PendingWithdraw.broadcast_at": datetime.datetime.now(),
                                                "PendingWithdraw.tracking_status": "matched_from_wallet"
                                            }
                                        }
                                    )
                                if not pending_user_profile:
                                    continue

                        if pending_sender is not None:
                            pending_user = pending_sender
                        elif pending_withdraw is not None:
                            pending_user = pending_withdraw
                        else:
                            pending_user = {"user_id": pending_user_profile["_id"]}

                        _user_sender = self.col_users.find_one({"_id": pending_user['user_id']})
                        if _user_sender is not None and not _is_tx_exist_withdraw and _tx['category'] == "spend":
                            if _tx['confirmations'] >= 2:
                                self.complete_confirmed_withdrawal(
                                    _tx,
                                    pending_user["user_id"],
                                    pending_withdraw=pending_withdraw
                                )
                                continue

                except DuplicateKeyError:
                    # Another worker claimed this tx record first.
                    continue
                except Exception as exc:
                    logger.error(exc, exc_info=True)

        self.reconcile_stale_pending_withdrawals(response['result'])

    def get_user_data(self):
        """
            Get user data
        """
        try:
            _user = self.col_users.find_one({"_id": self.user_id})
            if self.update_address_and_balance(_user):
                _user = self.col_users.find_one({"_id": self.user_id})
            return _user['Address'], to_decimal(_user['Balance']), to_decimal(_user['Locked']), _user['IsWithdraw']
        except Exception as exc:
            logger.error(exc, exc_info=True)
            return None, None, None, None

    def update_address_and_balance(self, _user):
        # Check if User has a Spark address
        valid = wallet_api.validate_address(_user['Address'][0])['result']
        is_valid_spark = 'isvalidSpark'
        if is_valid_spark in valid:
            # no update required
            return False
        else:
            # Get a spark address and update user
            spark_address = wallet_api.create_user_wallet()
            self.col_users.update_one(
                _user,
                {
                    "$set":
                        {
                            "Address": spark_address[0],
                        }
                }
            )
            return True

        # TODO: Check if balances should be updated as per the function name?
        # mints = wallet_api.listsparkmints()
        # if len(mints) > 0:

    def transactions_supported(self):
        if self._transactions_supported is not None:
            return self._transactions_supported

        try:
            hello = self.client.admin.command("hello")
            self._transactions_supported = bool(hello.get("setName") or hello.get("msg") == "isdbgrid")
        except Exception as exc:
            logger.warning("Failed to detect Mongo transaction support, falling back to non-transactional tips: %s", exc)
            self._transactions_supported = False
        return self._transactions_supported

    @contextmanager
    def pending_withdrawal_fallback_file_lock(self):
        # Protect fallback-file operations across both threads and processes.
        with PENDING_WITHDRAWAL_FALLBACK_LOCK:
            if fcntl is None:
                yield
                return

            with open(PENDING_WITHDRAWAL_FALLBACK_LOCK_FILE, "a", encoding="utf-8") as lock_handle:
                fcntl.flock(lock_handle.fileno(), fcntl.LOCK_EX)
                try:
                    yield
                finally:
                    fcntl.flock(lock_handle.fileno(), fcntl.LOCK_UN)

    def append_pending_withdrawal_fallback(self, tx_id, user_id):
        payload = {
            "txId": tx_id,
            "user_id": user_id,
            "created_at": datetime.datetime.now().isoformat()
        }
        with self.pending_withdrawal_fallback_file_lock():
            with open(PENDING_WITHDRAWAL_FALLBACK_FILE, "a", encoding="utf-8") as handle:
                handle.write(json.dumps(payload, sort_keys=True) + "\n")

    def find_pending_withdrawal_fallback(self, tx_id):
        try:
            with self.pending_withdrawal_fallback_file_lock():
                with open(PENDING_WITHDRAWAL_FALLBACK_FILE, "r", encoding="utf-8") as handle:
                    for line in handle:
                        stripped = line.strip()
                        if not stripped:
                            continue
                        entry = json.loads(stripped)
                        if entry.get("txId") == tx_id:
                            return entry
        except FileNotFoundError:
            return None
        except Exception as exc:
            logger.error(exc, exc_info=True)
        return None

    def remove_pending_withdrawal_fallback(self, tx_id, user_id):
        with self.pending_withdrawal_fallback_file_lock():
            try:
                with open(PENDING_WITHDRAWAL_FALLBACK_FILE, "r", encoding="utf-8") as handle:
                    lines = handle.readlines()
            except FileNotFoundError:
                return
            except Exception as exc:
                logger.error(exc, exc_info=True)
                return

            removed = False
            remaining_lines = []
            for line in lines:
                stripped = line.strip()
                if not stripped:
                    continue
                try:
                    entry = json.loads(stripped)
                except Exception:
                    remaining_lines.append(line)
                    continue

                if entry.get("txId") == tx_id and entry.get("user_id") == user_id and not removed:
                    removed = True
                    continue
                remaining_lines.append(line if line.endswith("\n") else line + "\n")

            if not removed:
                return

            temp_path = PENDING_WITHDRAWAL_FALLBACK_FILE + ".tmp"
            with open(temp_path, "w", encoding="utf-8") as handle:
                handle.writelines(remaining_lines)
            os.replace(temp_path, PENDING_WITHDRAWAL_FALLBACK_FILE)

    def record_pending_withdrawal(self, tx_id):
        tracking_doc = {
            "txId": tx_id,
            "status": "pending",
            "user_id": self.user_id,
            "created_at": datetime.datetime.now()
        }

        try:
            self.col_senders.update_one(
                {"txId": tx_id, "user_id": self.user_id},
                {"$set": tracking_doc},
                upsert=True
            )
            return True
        except Exception as exc:
            logger.error(exc, exc_info=True)
            self.send_to_logs(
                "Pending withdrawal tracking fallback\n"
                f"user_id={self.user_id} txid={tx_id} err={str(exc)}"
            )

        try:
            self.col_txs.update_one(
                {"txId": tx_id, "type": "withdraw_pending"},
                {
                    "$setOnInsert": {
                        "_id": str(uuid.uuid4()),
                        "txId": tx_id,
                        "type": "withdraw_pending",
                        "status": "pending",
                        "user_id": self.user_id,
                        "created_at": datetime.datetime.now(),
                        "note": "fallback pending withdrawal tracker"
                    }
                },
                upsert=True
            )
            return True
        except Exception as fallback_exc:
            logger.error(fallback_exc, exc_info=True)
            self.send_to_logs(
                "Pending withdrawal tracking unavailable\n"
                f"user_id={self.user_id} txid={tx_id} err={str(fallback_exc)}"
            )
            try:
                self.append_pending_withdrawal_fallback(tx_id, self.user_id)
                return True
            except Exception as file_exc:
                logger.error(file_exc, exc_info=True)
                self.send_to_logs(
                    "Pending withdrawal file fallback unavailable\n"
                    f"user_id={self.user_id} txid={tx_id} err={str(file_exc)}"
                )
                return False

    def find_untracked_pending_withdraw_user(self, tx):
        if tx.get("category") != "spend":
            return None

        tx_amount = to_decimal(abs(tx.get("amount", 0)))
        tx_address = tx.get("address")
        candidates = self.col_users.find(
            {
                "IsWithdraw": True,
                "$or": [
                    {"PendingWithdraw.txId": {"$exists": False}},
                    {"PendingWithdraw.txId": None}
                ]
            },
            {"_id": 1, "PendingWithdraw": 1, "Locked": 1}
        )

        matches = []
        for user in candidates:
            pending = user.get("PendingWithdraw") or {}
            pending_amount_raw = pending.get("locked_amount", user.get("Locked", 0))
            if pending_amount_raw is None:
                pending_amount_raw = user.get("Locked", 0)
            pending_amount = to_decimal(pending_amount_raw)
            if abs(tx_amount - pending_amount) > WITHDRAW_MATCH_EPSILON:
                continue

            pending_address = pending.get("address")
            if tx_address and pending_address and tx_address != pending_address:
                continue

            matches.append(user)

        if len(matches) != 1:
            return None
        return matches[0]

    def tx_matches_pending_withdrawal(self, tx, pending_withdraw):
        if tx.get("category") != "spend":
            return False

        tx_amount = to_decimal(abs(tx.get("amount", 0)))
        pending_amount_raw = pending_withdraw.get("locked_amount")
        if pending_amount_raw is None:
            return False
        pending_amount = to_decimal(pending_amount_raw)
        if abs(tx_amount - pending_amount) > WITHDRAW_MATCH_EPSILON:
            return False

        tx_address = tx.get("address")
        pending_address = pending_withdraw.get("address")
        if tx_address and pending_address and tx_address != pending_address:
            return False

        return True

    def to_datetime(self, value):
        if isinstance(value, datetime.datetime):
            return value
        if isinstance(value, str):
            try:
                return datetime.datetime.fromisoformat(value)
            except Exception:
                return None
        return None

    def tx_timestamp(self, tx):
        for key in ["timereceived", "time", "blocktime"]:
            raw_value = tx.get(key)
            if isinstance(raw_value, (int, float)):
                return int(raw_value)
            if isinstance(raw_value, str) and raw_value.isdigit():
                return int(raw_value)
        return None

    def load_spend_txs_for_reconciliation(self, oldest_requested_at):
        spend_txs = []
        requested_dt = self.to_datetime(oldest_requested_at)
        cutoff_timestamp = None
        if requested_dt is not None:
            cutoff_timestamp = int(requested_dt.timestamp()) - WITHDRAW_RECON_HISTORY_BUFFER_SECONDS

        skip = 0
        for _ in range(WITHDRAW_RECON_MAX_PAGES):
            response = self.wallet_api.get_txs_list(
                count=WITHDRAW_RECON_PAGE_SIZE,
                skip=skip
            )
            txs = response.get("result", [])
            if not txs:
                break

            spend_txs.extend(
                tx for tx in txs
                if tx.get("category") == "spend" and tx.get("txid")
            )

            if len(txs) < WITHDRAW_RECON_PAGE_SIZE:
                break

            if cutoff_timestamp is not None:
                page_timestamps = [self.tx_timestamp(tx) for tx in txs]
                page_timestamps = [timestamp for timestamp in page_timestamps if timestamp is not None]
                if page_timestamps and min(page_timestamps) <= cutoff_timestamp:
                    break

            skip += WITHDRAW_RECON_PAGE_SIZE

        return spend_txs

    def best_pending_withdraw_match(self, pending_withdraw, matching_txs):
        requested_at = self.to_datetime(pending_withdraw.get("requested_at"))
        if requested_at is None:
            return None, False

        requested_ts = int(requested_at.timestamp())
        scored = []
        for tx in matching_txs:
            tx_id = tx.get("txid")
            tx_ts = self.tx_timestamp(tx)
            if tx_id is None or tx_ts is None:
                continue
            scored.append((abs(tx_ts - requested_ts), -tx_ts, tx_id))

        if not scored:
            return None, False

        scored.sort()
        best = scored[0]
        is_unique = len(scored) == 1 or scored[1][0] > best[0]
        return best[2], is_unique

    def cancel_pending_withdrawal(self, user, tx_id, now):
        pending = user.get("PendingWithdraw") or {}
        locked_now = to_decimal(user.get("Locked", 0))
        requested_locked_raw = pending.get("locked_amount", locked_now)
        if requested_locked_raw is None:
            requested_locked_raw = locked_now
        requested_gross_raw = pending.get("gross_amount", requested_locked_raw)
        if requested_gross_raw is None:
            requested_gross_raw = requested_locked_raw

        requested_locked = to_decimal(requested_locked_raw)
        requested_gross = to_decimal(requested_gross_raw)
        locked_release = min(locked_now, requested_locked)
        refund_amount = requested_gross if requested_gross > 0 else locked_release
        if refund_amount <= 0:
            return False

        query = {
            "_id": user["_id"],
            "IsWithdraw": True
        }
        if tx_id:
            query["PendingWithdraw.txId"] = tx_id
        else:
            query["$or"] = [
                {"PendingWithdraw.txId": {"$exists": False}},
                {"PendingWithdraw.txId": None}
            ]

        update_ops = {
            "$set": {
                "IsWithdraw": False
            },
            "$unset": {
                "PendingWithdraw": ""
            },
            "$inc": {
                "Balance": decimal_to_store(refund_amount)
            }
        }
        if locked_release > 0:
            update_ops["$inc"]["Locked"] = decimal_to_store(-locked_release)

        result = self.col_users.update_one(query, update_ops)
        if result.modified_count != 1:
            return False

        if tx_id:
            self.col_senders.update_one(
                {"txId": tx_id, "status": "pending", "user_id": user["_id"]},
                {"$set": {"status": "dropped", "dropped_at": now}}
            )
            self.col_txs.update_one(
                {"txId": tx_id, "type": "withdraw_pending", "status": "pending", "user_id": user["_id"]},
                {"$set": {"status": "dropped", "dropped_at": now}}
            )
            self.remove_pending_withdrawal_fallback(tx_id, user["_id"])

        self.send_to_logs(
            "Auto-cancelled stale withdrawal\n"
            f"user_id={user['_id']} txid={tx_id if tx_id else 'unknown'}"
        )
        self.send_message(
            user["_id"],
            "<b>Your pending withdrawal did not propagate and was automatically cancelled. Your balance has been restored.</b>",
            parse_mode='HTML'
        )
        return True

    def complete_confirmed_withdrawal(self, tx, user_id, pending_withdraw=None):
        tx_id = tx.get("txid")
        if tx_id is None:
            return False

        now = datetime.datetime.now()
        user_sender = self.col_users.find_one({"_id": user_id})
        if user_sender is None:
            return False

        tx_amount = tx.get("amount")
        if tx_amount is None:
            tx_amount = (user_sender.get("PendingWithdraw") or {}).get("locked_amount", 0)
        value_in_coins = to_decimal(abs(tx_amount))

        tx_record = dict(tx)
        tx_record["txid"] = tx_id
        tx_record.setdefault("category", "spend")
        tx_record["type"] = "withdraw"
        tx_record["timestamp"] = now

        if pending_withdraw is None:
            pending_withdraw = self.col_txs.find_one(
                {"txId": tx_id, "type": "withdraw_pending", "status": "pending"}
            )

        self.col_txs.update_one(
            {"txId": tx_id, "type": "withdraw"},
            {
                "$set": tx_record,
                "$setOnInsert": {
                    "_id": str(uuid.uuid4()),
                    "txId": tx_id,
                    "type": "withdraw"
                }
            },
            upsert=True
        )
        self.col_txs.update_one(
            {"txId": tx_id, "type": "withdraw_pending", "status": "pending"},
            {"$set": {"status": "completed", "completed_at": now}}
        )

        current_locked = to_decimal(user_sender.get("Locked", 0))
        locked_deduction = min(current_locked, value_in_coins)
        fee_residue = current_locked - value_in_coins
        if fee_residue > 0 and fee_residue <= AV_FEE:
            locked_deduction = current_locked

        finalize_result = self.col_users.update_one(
            {
                "_id": user_sender["_id"],
                "IsWithdraw": True,
                "$or": [
                    {"PendingWithdraw.txId": tx_id},
                    {"PendingWithdraw.txId": {"$exists": False}},
                    {"PendingWithdraw.txId": None}
                ]
            },
            {
                "$inc": {
                    "Locked": decimal_to_store(-locked_deduction),
                },
                "$set": {
                    "IsWithdraw": False
                },
                "$unset": {
                    "PendingWithdraw": ""
                },
            }
        )
        user_finalized = finalize_result.modified_count == 1

        if not user_finalized:
            refreshed = self.col_users.find_one(
                {"_id": user_sender["_id"]},
                {"IsWithdraw": 1, "PendingWithdraw.txId": 1}
            )
            if refreshed is not None and refreshed.get("IsWithdraw", False):
                pending_tx_id = (refreshed.get("PendingWithdraw") or {}).get("txId")
                if pending_tx_id not in [None, tx_id]:
                    logger.warning(
                        "Skip withdraw completion for user %s: pending tx mismatch (%s != %s)",
                        user_sender["_id"], pending_tx_id, tx_id
                    )
                    return False

        sender_address = user_sender.get("Address", "")
        if isinstance(sender_address, list):
            sender_address = sender_address[0] if sender_address else ""
        if user_finalized and sender_address:
            self.create_send_tips_image(
                user_sender["_id"],
                "{0:.8f}".format(value_in_coins),
                f"{str(sender_address)[:8]}..."
            )

        self.col_senders.update_one(
            {"txId": tx_id, "status": "pending", "user_id": user_sender["_id"]},
            {"$set": {"status": "completed"}}
        )
        self.remove_pending_withdrawal_fallback(tx_id, user_sender["_id"])
        logger.info("*Withdrawal Success* Address %s deducted %s FIRO",
                    user_sender.get("Address"), value_in_coins)
        return True

    def reconcile_stale_pending_withdrawals(self, tx_list):
        try:
            now = datetime.datetime.now()
            stale_before = now - datetime.timedelta(seconds=PENDING_WITHDRAWAL_STALE_SECONDS)
            tracked_users = self.col_users.find(
                {
                    "IsWithdraw": True,
                    "PendingWithdraw.txId": {"$exists": True, "$ne": None}
                },
                {
                    "_id": 1,
                    "PendingWithdraw": 1
                }
            )
            for tracked_user in tracked_users:
                tracked_tx_id = (tracked_user.get("PendingWithdraw") or {}).get("txId")
                if not tracked_tx_id:
                    continue
                tracked_withdraw = self.col_txs.find_one({"txId": tracked_tx_id, "type": "withdraw"})
                if tracked_withdraw is None:
                    continue
                tx_for_completion = dict(tracked_withdraw)
                tx_for_completion["txid"] = tracked_tx_id
                tx_for_completion.setdefault("category", "spend")
                self.complete_confirmed_withdrawal(tx_for_completion, tracked_user["_id"])

            stale_untracked_users = list(self.col_users.find(
                {
                    "IsWithdraw": True,
                    "PendingWithdraw.requested_at": {"$lte": stale_before},
                    "$or": [
                        {"PendingWithdraw.txId": {"$exists": False}},
                        {"PendingWithdraw.txId": None}
                    ]
                },
                {
                    "_id": 1,
                    "Locked": 1,
                    "PendingWithdraw": 1
                }
            ))

            spend_txs = [
                tx for tx in tx_list
                if tx.get("category") == "spend" and tx.get("txid")
            ]

            if stale_untracked_users:
                requested_times = [
                    self.to_datetime((user.get("PendingWithdraw") or {}).get("requested_at"))
                    for user in stale_untracked_users
                ]
                requested_times = [requested_time for requested_time in requested_times if requested_time is not None]
                oldest_requested = min(requested_times) if requested_times else None
                try:
                    spend_txs = self.load_spend_txs_for_reconciliation(oldest_requested)
                except Exception as exc:
                    logger.error(exc, exc_info=True)

            known_spend_tx_map = {tx.get("txid"): tx for tx in spend_txs if tx.get("txid")}

            for user in stale_untracked_users:
                pending = user.get("PendingWithdraw") or {}
                matching_txs = [
                    tx
                    for tx in spend_txs
                    if self.tx_matches_pending_withdrawal(tx, pending)
                ]
                matching_txids = [tx.get("txid") for tx in matching_txs if tx.get("txid")]

                if len(matching_txids) == 1:
                    self.col_users.update_one(
                        {
                            "_id": user["_id"],
                            "IsWithdraw": True,
                            "$or": [
                                {"PendingWithdraw.txId": {"$exists": False}},
                                {"PendingWithdraw.txId": None}
                            ]
                        },
                        {
                            "$set": {
                                "PendingWithdraw.txId": matching_txids[0],
                                "PendingWithdraw.broadcast_at": now,
                                "PendingWithdraw.tracking_status": "matched_from_wallet"
                            },
                            "$unset": {
                                "PendingWithdraw.no_match_since": "",
                                "PendingWithdraw.ambiguous_since": "",
                                "PendingWithdraw.unconfirmed_since": ""
                            }
                        }
                    )
                    continue

                if len(matching_txids) > 1:
                    best_txid, is_unique = self.best_pending_withdraw_match(pending, matching_txs)
                    ambiguous_since = self.to_datetime(pending.get("ambiguous_since"))
                    ambiguous_expired = (
                        ambiguous_since is not None and
                        (now - ambiguous_since).total_seconds() >= PENDING_WITHDRAWAL_AMBIGUOUS_TIMEOUT_SECONDS
                    )

                    if best_txid is None and ambiguous_expired:
                        best_txid = sorted(matching_txids)[0]

                    if best_txid is not None and (is_unique or ambiguous_expired):
                        self.col_users.update_one(
                            {
                                "_id": user["_id"],
                                "IsWithdraw": True,
                                "$or": [
                                    {"PendingWithdraw.txId": {"$exists": False}},
                                    {"PendingWithdraw.txId": None}
                                ]
                            },
                            {
                                "$set": {
                                    "PendingWithdraw.txId": best_txid,
                                    "PendingWithdraw.broadcast_at": now,
                                    "PendingWithdraw.tracking_status": (
                                        "matched_from_wallet" if is_unique
                                        else "matched_from_wallet_timeout"
                                    )
                                },
                                "$unset": {
                                    "PendingWithdraw.no_match_since": "",
                                    "PendingWithdraw.ambiguous_since": "",
                                    "PendingWithdraw.unconfirmed_since": ""
                                }
                            }
                        )
                        continue

                    update_payload = {
                        "$set": {
                            "PendingWithdraw.tracking_status": "ambiguous_candidates"
                        },
                        "$unset": {
                            "PendingWithdraw.no_match_since": ""
                        }
                    }
                    if ambiguous_since is None:
                        update_payload["$set"]["PendingWithdraw.ambiguous_since"] = now
                    self.col_users.update_one(
                        {
                            "_id": user["_id"],
                            "IsWithdraw": True,
                            "$or": [
                                {"PendingWithdraw.txId": {"$exists": False}},
                                {"PendingWithdraw.txId": None}
                            ]
                        },
                        update_payload
                    )
                    continue

                no_match_since = self.to_datetime(pending.get("no_match_since"))
                if no_match_since is None:
                    self.col_users.update_one(
                        {
                            "_id": user["_id"],
                            "IsWithdraw": True,
                            "$or": [
                                {"PendingWithdraw.txId": {"$exists": False}},
                                {"PendingWithdraw.txId": None}
                            ]
                        },
                        {
                            "$set": {
                                "PendingWithdraw.no_match_since": now,
                                "PendingWithdraw.tracking_status": "awaiting_wallet_match"
                            },
                            "$unset": {
                                "PendingWithdraw.ambiguous_since": ""
                            }
                        }
                    )
                    continue

                if (now - no_match_since).total_seconds() >= PENDING_WITHDRAWAL_NO_MATCH_TIMEOUT_SECONDS:
                    self.cancel_pending_withdrawal(user, None, now)

            stale_users = self.col_users.find(
                {
                    "IsWithdraw": True,
                    "PendingWithdraw.txId": {"$exists": True, "$ne": None},
                    "PendingWithdraw.requested_at": {"$lte": stale_before}
                },
                {
                    "_id": 1,
                    "Locked": 1,
                    "PendingWithdraw": 1
                }
            )

            for user in stale_users:
                pending = user.get("PendingWithdraw") or {}
                tx_id = pending.get("txId")
                if not tx_id:
                    continue

                known_withdraw = self.col_txs.find_one({"txId": tx_id, "type": "withdraw"})
                if known_withdraw is not None:
                    tx_for_completion = dict(known_withdraw)
                    tx_for_completion["txid"] = tx_id
                    tx_for_completion.setdefault("category", "spend")
                    self.complete_confirmed_withdrawal(tx_for_completion, user["_id"])
                    continue

                tx_missing_from_wallet = False
                tx_result = None
                try:
                    tx_status = self.wallet_api.get_tx_status(tx_id)
                    if tx_status.get("error"):
                        err_text = str(tx_status.get("error")).lower()
                        tx_missing_from_wallet = (
                            "invalid or non-wallet transaction id" in err_text
                            or "not found" in err_text
                        )
                    else:
                        tx_result = tx_status.get("result")
                except Exception as exc:
                    logger.error(exc, exc_info=True)
                    continue

                if tx_missing_from_wallet:
                    tx_history = known_spend_tx_map.get(tx_id)
                    if tx_history is None:
                        try:
                            requested_at = self.to_datetime((pending or {}).get("requested_at"))
                            spend_history = self.load_spend_txs_for_reconciliation(requested_at)
                            for spend_tx in spend_history:
                                spend_txid = spend_tx.get("txid")
                                if spend_txid:
                                    known_spend_tx_map[spend_txid] = spend_tx
                            tx_history = known_spend_tx_map.get(tx_id)
                        except Exception as history_exc:
                            logger.error(history_exc, exc_info=True)

                    if tx_history is not None:
                        tx_result = dict(tx_history)
                        tx_result["txid"] = tx_id
                        tx_result.setdefault("category", "spend")
                        tx_missing_from_wallet = False
                    else:
                        missing_since = self.to_datetime(pending.get("missing_since"))
                        if missing_since is None:
                            self.col_users.update_one(
                                {"_id": user["_id"], "IsWithdraw": True, "PendingWithdraw.txId": tx_id},
                                {
                                    "$set": {
                                        "PendingWithdraw.missing_since": now,
                                        "PendingWithdraw.tracking_status": "wallet_tx_missing"
                                    }
                                }
                            )
                            continue

                        missing_age_seconds = (now - missing_since).total_seconds()
                        if missing_age_seconds < PENDING_WITHDRAWAL_MISSING_TIMEOUT_SECONDS:
                            continue

                        self.cancel_pending_withdrawal(user, tx_id, now)
                        continue

                if tx_result is None:
                    continue

                if pending.get("missing_since") is not None:
                    self.col_users.update_one(
                        {"_id": user["_id"], "IsWithdraw": True, "PendingWithdraw.txId": tx_id},
                        {"$unset": {"PendingWithdraw.missing_since": ""}}
                    )

                try:
                    confirmations = int(tx_result.get("confirmations", 0))
                except Exception:
                    confirmations = 0

                if confirmations >= 2:
                    tx_for_completion = dict(tx_result)
                    tx_for_completion["txid"] = tx_id
                    tx_for_completion.setdefault("category", "spend")
                    self.complete_confirmed_withdrawal(
                        tx_for_completion,
                        user["_id"]
                    )
                    continue

                if confirmations < 0 or bool(tx_result.get("abandoned")):
                    self.cancel_pending_withdrawal(user, tx_id, now)
                    continue

                unconfirmed_since = self.to_datetime(pending.get("unconfirmed_since"))
                if unconfirmed_since is None:
                    tx_history = known_spend_tx_map.get(tx_id)
                    tx_timestamp = self.tx_timestamp(tx_history) if tx_history is not None else None
                    if tx_timestamp is None:
                        tx_timestamp = self.tx_timestamp(tx_result)
                    if tx_timestamp is not None:
                        unconfirmed_since = datetime.datetime.fromtimestamp(tx_timestamp)
                    else:
                        unconfirmed_since = (
                            self.to_datetime(pending.get("broadcast_at"))
                            or self.to_datetime(pending.get("requested_at"))
                            or now
                        )
                    self.col_users.update_one(
                        {"_id": user["_id"], "IsWithdraw": True, "PendingWithdraw.txId": tx_id},
                        {
                            "$set": {
                                "PendingWithdraw.unconfirmed_since": unconfirmed_since,
                                "PendingWithdraw.tracking_status": "awaiting_confirmations"
                            },
                            "$unset": {
                                "PendingWithdraw.missing_since": ""
                            }
                        }
                    )

                unconfirmed_age_seconds = (now - unconfirmed_since).total_seconds()
                if unconfirmed_age_seconds >= PENDING_WITHDRAWAL_UNCONFIRMED_HARD_TIMEOUT_SECONDS:
                    self.cancel_pending_withdrawal(user, tx_id, now)
                    continue

                if (
                    confirmations <= 0 and tx_result.get("trusted") is False and
                    unconfirmed_age_seconds >= PENDING_WITHDRAWAL_UNCONFIRMED_SOFT_TIMEOUT_SECONDS
                ):
                    self.cancel_pending_withdrawal(user, tx_id, now)
        except Exception as exc:
            logger.error(exc, exc_info=True)

    def create_pending_tip_transfer(self, transfer_id, receiver_id, store_amount, log_type):
        existing = self.col_tip_logs.find_one({"_id": transfer_id}, {"_id": 1})
        if existing is not None:
            return

        self.col_tip_logs.insert_one(
            {
                "_id": transfer_id,
                "type": log_type,
                "from_user_id": self.user_id,
                "to_user_id": receiver_id,
                "amount": store_amount,
                "status": "pending",
                "timestamp": datetime.datetime.now()
            }
        )

    def claim_tip_transfer(self, transfer_id):
        now = datetime.datetime.now()
        lease_expires = now + datetime.timedelta(seconds=TIP_TRANSFER_LEASE_SECONDS)
        return self.col_tip_logs.find_one_and_update(
            {
                "_id": transfer_id,
                "status": {"$in": ["pending", "debited", "credited"]},
                "$or": [
                    {"lease_owner": self.tip_worker_id},
                    {"lease_expires_at": {"$exists": False}},
                    {"lease_expires_at": {"$lte": now}},
                ]
            },
            {
                "$set": {
                    "lease_owner": self.tip_worker_id,
                    "lease_expires_at": lease_expires,
                    "lease_updated_at": now,
                }
            },
            return_document=ReturnDocument.AFTER
        )

    def release_tip_transfer_lease(self, transfer_id):
        self.col_tip_logs.update_one(
            {"_id": transfer_id, "lease_owner": self.tip_worker_id},
            {"$unset": {"lease_owner": "", "lease_expires_at": "", "lease_updated_at": ""}}
        )

    def advance_tip_transfer(self, transfer_id):
        with self.tip_transfer_locks_guard:
            transfer_lock = self.tip_transfer_locks.setdefault(transfer_id, threading.Lock())

        with transfer_lock:
            transfer = self.claim_tip_transfer(transfer_id)
            if transfer is None:
                return False

            try:
                sender_id = transfer["from_user_id"]
                receiver_id = transfer["to_user_id"]
                store_amount = transfer["amount"]

                sender_has_marker = self.col_users.find_one(
                    {"_id": sender_id, "PendingTipDebits": transfer_id},
                    {"_id": 1}
                ) is not None
                receiver_has_marker = self.col_users.find_one(
                    {"_id": receiver_id, "PendingTipCredits": transfer_id},
                    {"_id": 1}
                ) is not None

                if not sender_has_marker:
                    sender_updated = self.col_users.find_one_and_update(
                        {
                            "_id": sender_id,
                            "Balance": {"$gte": store_amount},
                            "PendingTipDebits": {"$ne": transfer_id}
                        },
                        {
                            "$inc": {"Balance": -store_amount},
                            "$addToSet": {"PendingTipDebits": transfer_id}
                        },
                        return_document=ReturnDocument.AFTER
                    )
                    if not sender_updated:
                        sender_has_marker = self.col_users.find_one(
                            {"_id": sender_id, "PendingTipDebits": transfer_id},
                            {"_id": 1}
                        ) is not None
                        transfer_state = self.col_tip_logs.find_one({"_id": transfer_id}, {"status": 1}) or {}

                        if not (sender_has_marker or transfer_state.get("status") in ["debited", "credited", "completed"]):
                            self.col_tip_logs.update_one(
                                {
                                    "_id": transfer_id,
                                    "lease_owner": self.tip_worker_id,
                                    "status": {"$in": ["pending", "debited"]}
                                },
                                {
                                    "$set": {
                                        "status": "failed_insufficient",
                                        "failed_at": datetime.datetime.now()
                                    },
                                    "$unset": {
                                        "lease_owner": "",
                                        "lease_expires_at": "",
                                        "lease_updated_at": "",
                                    }
                                }
                            )
                            raise InsufficientBalanceError()

                    sender_has_marker = True
                    # Monotonic transition: never force status backward from credited/completed.
                    self.col_tip_logs.update_one(
                        {
                            "_id": transfer_id,
                            "lease_owner": self.tip_worker_id,
                            "status": "pending"
                        },
                        {"$set": {"status": "debited"}}
                    )

                if not receiver_has_marker:
                    receiver_result = self.col_users.update_one(
                        {
                            "_id": receiver_id,
                            "PendingTipCredits": {"$ne": transfer_id}
                        },
                        {
                            "$inc": {"Balance": store_amount},
                            "$addToSet": {"PendingTipCredits": transfer_id}
                        }
                    )
                    if receiver_result.matched_count != 1:
                        receiver_has_marker = self.col_users.find_one(
                            {"_id": receiver_id, "PendingTipCredits": transfer_id},
                            {"_id": 1}
                        ) is not None
                        transfer_state = self.col_tip_logs.find_one({"_id": transfer_id}, {"status": 1}) or {}

                        if not (receiver_has_marker or transfer_state.get("status") in ["credited", "completed"]):
                            self.col_users.update_one(
                                {"_id": sender_id, "PendingTipDebits": transfer_id},
                                {
                                    "$inc": {"Balance": store_amount},
                                    "$pull": {"PendingTipDebits": transfer_id}
                                }
                            )
                            self.col_tip_logs.update_one(
                                {
                                    "_id": transfer_id,
                                    "lease_owner": self.tip_worker_id,
                                    "status": {"$in": ["pending", "debited", "credited"]}
                                },
                                {
                                    "$set": {
                                        "status": "failed_receiver",
                                        "failed_at": datetime.datetime.now()
                                    },
                                    "$unset": {
                                        "lease_owner": "",
                                        "lease_expires_at": "",
                                        "lease_updated_at": "",
                                    }
                                }
                            )
                            raise RuntimeError("Receiver account disappeared during tip transfer")

                    receiver_has_marker = True
                    # Monotonic transition: pending/debited -> credited.
                    self.col_tip_logs.update_one(
                        {
                            "_id": transfer_id,
                            "lease_owner": self.tip_worker_id,
                            "status": {"$in": ["pending", "debited"]}
                        },
                        {"$set": {"status": "credited"}}
                    )

                completion_result = self.col_tip_logs.update_one(
                    {
                        "_id": transfer_id,
                        "lease_owner": self.tip_worker_id,
                        "status": {"$in": ["pending", "debited", "credited"]}
                    },
                    {
                        "$set": {
                            "status": "completed",
                            "completed_at": datetime.datetime.now()
                        },
                        "$unset": {
                            "lease_owner": "",
                            "lease_expires_at": "",
                            "lease_updated_at": "",
                        }
                    }
                )
                if completion_result.modified_count != 1:
                    # Lost lease or another worker completed; keep markers intact.
                    return False

                if sender_has_marker:
                    self.col_users.update_one(
                        {"_id": sender_id},
                        {"$pull": {"PendingTipDebits": transfer_id}}
                    )
                if receiver_has_marker:
                    self.col_users.update_one(
                        {"_id": receiver_id},
                        {"$pull": {"PendingTipCredits": transfer_id}}
                    )
                return True
            except InsufficientBalanceError:
                raise
            except Exception:
                # Let another worker resume quickly after transient failures.
                self.release_tip_transfer_lease(transfer_id)
                raise

    def get_tip_transfer_status(self, transfer_id):
        transfer = self.col_tip_logs.find_one({"_id": transfer_id}, {"status": 1})
        if transfer is None:
            return None
        return transfer.get("status")

    def wait_tip_transfer_terminal_status(self, transfer_id, timeout_seconds=3):
        deadline = time.time() + timeout_seconds
        while True:
            status = self.get_tip_transfer_status(transfer_id)
            if status in ["completed", "failed_insufficient", "failed_receiver"]:
                return status

            if time.time() >= deadline:
                return status

            try:
                self.advance_tip_transfer(transfer_id)
            except InsufficientBalanceError:
                return "failed_insufficient"
            except Exception:
                pass
            time.sleep(0.1)

    def reconcile_pending_tips(self):
        try:
            pending_transfers = self.col_tip_logs.find(
                {"status": {"$in": ["pending", "debited", "credited"]}}
            )
            for transfer in pending_transfers:
                try:
                    self.advance_tip_transfer(transfer["_id"])
                except InsufficientBalanceError:
                    continue
                except Exception as exc:
                    logger.error(exc, exc_info=True)
        except Exception as exc:
            logger.error(exc, exc_info=True)

    def send_tip_without_transactions(self, transfer_id, receiver_id, store_amount, log_type):
        self.create_pending_tip_transfer(transfer_id, receiver_id, store_amount, log_type)
        self.advance_tip_transfer(transfer_id)
        status = self.wait_tip_transfer_terminal_status(transfer_id)
        if status == "completed":
            return
        if status == "failed_insufficient":
            raise InsufficientBalanceError()
        if status == "failed_receiver":
            raise RuntimeError("Receiver account disappeared during tip transfer")
        raise TipTransferInProgressError(
            f"Tip transfer {transfer_id} is not completed yet (status={status})"
        )

    def send_tip_with_transaction(self, transfer_id, receiver_id, store_amount, log_type):
        def callback(session):
            sender_updated = self.col_users.find_one_and_update(
                {"_id": self.user_id, "Balance": {"$gte": store_amount}},
                {"$inc": {"Balance": -store_amount}},
                return_document=ReturnDocument.AFTER,
                session=session
            )
            if not sender_updated:
                raise InsufficientBalanceError()

            receiver_result = self.col_users.update_one(
                {"_id": receiver_id},
                {"$inc": {"Balance": store_amount}},
                session=session
            )
            if receiver_result.matched_count != 1:
                raise RuntimeError("Receiver account disappeared during tip transfer")

            self.col_tip_logs.insert_one(
                {
                    "_id": transfer_id,
                    "type": log_type,
                    "from_user_id": self.user_id,
                    "to_user_id": receiver_id,
                    "amount": store_amount,
                    "status": "completed",
                    "timestamp": datetime.datetime.now(),
                    "completed_at": datetime.datetime.now()
                },
                session=session
            )

        with self.client.start_session() as session:
            session.with_transaction(callback)

    def withdraw_coins(self, address, amount, comment=""):
        """
            Withdraw coins to address with params:
            address
            amount

            The user pays `amount` from their balance. The network receives
            `amount - AV_FEE` and the fee is charged immediately. Only the net
            on-chain spend amount is moved to Locked until confirmed.
        """
        try:
            try:
                amount = to_decimal(amount)
                if amount <= 0:
                    raise ValueError("Amount must be positive")
            except Exception as exc:
                self.send_message(self.user_id,
                                  dictionary['incorrect_amount'],
                                  parse_mode='HTML')
                logger.error(exc, exc_info=True)
                return

            validate = self.wallet_api.validate_address(address)['result']
            is_valid_spark = 'isvalidSpark'
            is_valid_firo = 'isvalid'
            if is_valid_spark not in validate and is_valid_firo not in validate:
                self.send_message(
                    self.user_id,
                    "<b>You specified incorrect address</b>",
                    parse_mode='HTML'
                )
                return

            if amount <= AV_FEE:
                self.send_message(
                    self.user_id,
                    "<b>Amount must be greater than the fee (%s FIRO)</b>" % AV_FEE,
                    parse_mode='HTML'
                )
                return

            locked_amount = amount - AV_FEE
            store_amount = decimal_to_store(amount)
            store_locked = decimal_to_store(locked_amount)

            requested_at = datetime.datetime.now()

            # Atomic check-and-deduct: only succeeds if Balance >= amount.
            user = self.col_users.find_one_and_update(
                {
                    "_id": self.user_id,
                    "Balance": {"$gte": store_amount},
                    "IsWithdraw": {"$ne": True}
                },
                {
                    "$inc": {
                        "Balance": -store_amount,
                        "Locked": store_locked,
                    },
                    "$set": {
                        "IsWithdraw": True,
                        "PendingWithdraw": {
                            "address": address,
                            "gross_amount": store_amount,
                            "locked_amount": store_locked,
                            "requested_at": requested_at,
                            "txId": None,
                            "tracking_status": "pre_broadcast"
                        }
                    }
                },
                return_document=ReturnDocument.AFTER
            )
            if not user:
                current_user = self.col_users.find_one({"_id": self.user_id}, {"IsWithdraw": 1})
                if current_user is not None and current_user.get("IsWithdraw", False):
                    self.send_message(
                        self.user_id,
                        "<b>You already have a pending withdrawal. Please wait for confirmation.</b>",
                        parse_mode='HTML'
                    )
                else:
                    self.insufficient_balance_image()
                return

            try:
                # Preserve the pre-PR fee semantics: the user spends `amount`
                # in total, and the on-chain spend is `amount - AV_FEE`.
                response = self.wallet_api.spendspark(
                    address,
                    float(locked_amount),
                    comment
                )
                logger.info("Withdraw response: %s", response)
            except Exception as exc:
                self.col_users.update_one(
                    {"_id": self.user_id, "IsWithdraw": True},
                    {
                        "$set": {
                            "PendingWithdraw.tracking_status": "broadcast_unknown",
                            "PendingWithdraw.broadcast_unknown_since": datetime.datetime.now()
                        }
                    }
                )
                logger.error(exc, exc_info=True)
                self.send_message(
                    self.user_id,
                    "<b>Withdrawal broadcast outcome is temporarily unknown. Do not retry now; reconciliation will continue automatically.</b>",
                    parse_mode='HTML'
                )
                self.send_to_logs(
                    "Withdrawal broadcast outcome unknown\n"
                    f"user_id={self.user_id} amount={amount} address={address} err={str(exc)}"
                )
                return

            if response.get('error'):
                self.col_users.update_one(
                    {"_id": self.user_id},
                    {
                        "$inc": {
                            "Balance": store_amount,
                            "Locked": -store_locked,
                        },
                        "$set": {
                            "IsWithdraw": False
                        },
                        "$unset": {
                            "PendingWithdraw": ""
                        }
                    }
                )
                self.send_message(
                    self.user_id, "Not enough inputs. Try to repeat a bit later!"
                )
                self.send_to_logs(f"Unavailable Withdraw\n{str(response)}")
                return

            if 'result' not in response or not response.get('result'):
                self.col_users.update_one(
                    {"_id": self.user_id, "IsWithdraw": True},
                    {
                        "$set": {
                            "PendingWithdraw.tracking_status": "broadcast_unknown",
                            "PendingWithdraw.broadcast_unknown_since": datetime.datetime.now()
                        }
                    }
                )
                self.send_message(
                    self.user_id,
                    "<b>Withdrawal broadcast outcome is temporarily unknown. Do not retry now; reconciliation will continue automatically.</b>",
                    parse_mode='HTML'
                )
                self.send_to_logs(
                    "Withdrawal missing txid in RPC response\n"
                    f"user_id={self.user_id} amount={amount} address={address} response={response}"
                )
                return

            try:
                self.col_users.update_one(
                    {"_id": self.user_id, "IsWithdraw": True},
                    {
                        "$set": {
                            "PendingWithdraw.txId": response['result'],
                            "PendingWithdraw.broadcast_at": datetime.datetime.now(),
                            "PendingWithdraw.tracking_status": "broadcasted"
                        }
                    }
                )
            except Exception as exc:
                logger.error(exc, exc_info=True)
                self.send_to_logs(
                    "Unable to persist withdrawal txid into user profile\n"
                    f"user_id={self.user_id} txid={response['result']} err={str(exc)}"
                )

            if not self.record_pending_withdrawal(response['result']):
                self.col_users.update_one(
                    {"_id": self.user_id, "IsWithdraw": True},
                    {"$set": {"PendingWithdraw.tracking_status": "user_profile_only"}}
                )
                self.send_to_logs(
                    "Withdrawal broadcast with degraded tracking; relying on user profile reconciliation\n"
                    f"user_id={self.user_id} txid={response['result']}"
                )
                self.send_message(
                    self.user_id,
                    "<b>Withdrawal broadcast succeeded. Tracking is degraded, but reconciliation remains automatic. Txid:</b> <pre>%s</pre>" % response['result'],
                    parse_mode='HTML'
                )
            else:
                self.col_users.update_one(
                    {"_id": self.user_id, "IsWithdraw": True},
                    {"$set": {"PendingWithdraw.tracking_status": "tracked"}}
                )

            self.withdraw_image(self.user_id,
                                "{0:.8f}".format(amount),
                                address,
                                msg=f"Your txId {response['result']}")

        except Exception as exc:
            logger.error(exc, exc_info=True)

    def tip_user(self, username, amount, comment, _type=None):
        """
            Tip user with params:
            username
            amount
        """
        try:
            try:
                amount = to_decimal(amount)
                if amount < Decimal('0.00000001'):
                    raise ValueError("Amount too small")
            except Exception as exc:
                self.incorrect_parametrs_image()
                logger.error(exc, exc_info=True)
                return

            username = username.replace('@', '')

            _user = self.col_users.find_one({"username": username})
            _is_username_exists = _user is not None

            if not _is_username_exists:
                self.send_message(self.user_id,
                                  dictionary['username_error'],
                                  parse_mode='HTML')
                return

            self.send_tip(_user['_id'], amount, _type, comment)

        except Exception as exc:
            logger.error(exc, exc_info=True)

    def tip_in_the_chat(self, amount, comment="", _type=None):
        """
            Send a tip to user in the chat
        """
        try:
            try:
                amount = to_decimal(amount)
                if amount < Decimal('0.00000001'):
                    raise ValueError("Amount too small")
            except Exception as exc:
                self.incorrect_parametrs_image()
                logger.error(exc, exc_info=True)
                return

            self.send_tip(
                self.message.reply_to_message.from_user.id,
                amount,
                _type,
                comment
            )

        except Exception as exc:
            logger.error(exc, exc_info=True)

    def send_tip(self, user_id, amount, _type, comment):
        """
            Send tip to user with params
            user_id - user identifier
            amount - amount of a tip

            Uses atomic find_one_and_update with $gte guard to prevent
            spending more than the sender's balance.
        """
        try:
            if self.user_id == user_id:
                self.send_message(
                    self.user_id,
                    "<b>You can't send tips to yourself!</b>",
                    parse_mode='HTML'
                )
                return

            _user_receiver = self.col_users.find_one({"_id": user_id})

            if _user_receiver is None or _user_receiver['IsVerified'] is False:
                self.send_message(self.user_id,
                                  dictionary['username_error'],
                                  parse_mode='HTML')
                return

            if _type == 'anonymous':
                sender_name = str(_type).title()
            else:
                sender_name = self.first_name

            store_amount = decimal_to_store(amount)
            log_type = "atip" if _type == 'anonymous' else "tip"
            transfer_id = str(uuid.uuid4())

            try:
                if self.transactions_supported():
                    self.send_tip_with_transaction(transfer_id, _user_receiver['_id'], store_amount, log_type)
                else:
                    self.send_tip_without_transactions(transfer_id, _user_receiver['_id'], store_amount, log_type)
            except InsufficientBalanceError:
                self.insufficient_balance_image()
                return
            except (ConfigurationError, OperationFailure) as exc:
                if not is_transaction_topology_error(exc):
                    if self.col_tip_logs.find_one({"_id": transfer_id, "status": "completed"}) is not None:
                        logger.warning("Tip transfer %s committed despite transaction exception: %s", transfer_id, exc)
                    else:
                        logger.error(exc, exc_info=True)
                        self.send_message(
                            self.user_id,
                            "<b>Tip transfer outcome is temporarily unknown. Please check your balance before retrying.</b>",
                            parse_mode='HTML'
                        )
                        return
                else:
                    logger.warning("Mongo transactions unavailable; falling back to durable tip transfer: %s", exc)
                    self._transactions_supported = False
                    logger.error(exc, exc_info=True)
                    try:
                        self.send_tip_without_transactions(transfer_id, _user_receiver['_id'], store_amount, log_type)
                    except InsufficientBalanceError:
                        self.insufficient_balance_image()
                        return
                    except Exception as rollback_exc:
                        logger.error(rollback_exc, exc_info=True)
                        self.send_message(
                            self.user_id,
                            "<b>Tip transfer outcome is temporarily unknown. Please check your balance before retrying.</b>",
                            parse_mode='HTML'
                        )
                        return
            except Exception as exc:
                if self.col_tip_logs.find_one({"_id": transfer_id, "status": "completed"}) is not None:
                    logger.warning("Tip transfer %s completed despite exception: %s", transfer_id, exc)
                else:
                    logger.error(exc, exc_info=True)
                    self.send_message(
                        self.user_id,
                        "<b>Tip transfer outcome is temporarily unknown. Please check your balance before retrying.</b>",
                        parse_mode='HTML'
                    )
                    return

            self.create_send_tips_image(
                self.user_id,
                "{0:.8f}".format(amount),
                _user_receiver['first_name'],
                comment
            )

            self.create_receive_tips_image(
                _user_receiver['_id'],
                "{0:.8f}".format(amount),
                sender_name,
                comment
            )

        except Exception as exc:
            logger.error(exc, exc_info=True)

    def create_receive_tips_image(self, user_id, amount, first_name, comment=""):
        try:
            im = Image.open("images/receive_template.png")
            d = ImageDraw.Draw(im)

            location_f = (266, 21)
            location_s = (266, 45)
            location_t = (266, 67)
            if "Deposit" in first_name:
                d.text(location_f, "%s" % first_name, font=bold, fill='#000000')
                d.text(location_s, "has recharged", font=regular, fill='#000000')
                d.text(location_t, "%s Firo" % "{0:.4f}".format(float(amount)), font=bold, fill='#000000')

            else:
                d.text(location_f, "%s" % first_name, font=bold, fill='#000000')
                d.text(location_s, "sent you a tip of", font=regular, fill='#000000')
                d.text(location_t, "%s Firo" % "{0:.4f}".format(float(amount)), font=bold, fill='#000000')

            receive_img = 'receive.png'
            im.save(receive_img)
            if comment == "":
                self.bot.send_photo(
                    user_id,
                    open(receive_img, 'rb')
                )
            else:
                self.bot.send_photo(
                    user_id,
                    open(receive_img, 'rb'),
                    caption="<b>Comment:</b> <i>%s</i>" % self.cleanhtml(comment),
                    parse_mode='HTML'
                )


        except Exception as exc:
            try:
                logger.error(exc, exc_info=True)
                if 'blocked' in str(exc):
                    self.send_message(self.group_id,
                                      "<a href='tg://user?id=%s'>User</a> <b>needs to unblock the bot in order to check their balance!</b>" % user_id,
                                      parse_mode='HTML')
            except Exception as exc:
                logger.error(exc, exc_info=True)

    def create_send_tips_image(self, user_id, amount, first_name, comment=""):
        try:
            im = Image.open("images/send_template.png")

            d = ImageDraw.Draw(im)
            location_f = (276, 21)
            location_s = (276, 45)
            location_t = (276, 67)
            d.text(location_f, "%s Firo" % "{0:.4f}".format(float(amount)), font=bold, fill='#000001')
            d.text(location_s, "tip was sent to", font=regular, fill='#000000')
            d.text(location_t, "%s" % first_name, font=bold, fill='#000000')
            send_img = 'send.png'
            im.save(send_img)
            if comment == "":
                self.bot.send_photo(
                    user_id,
                    open(send_img, 'rb'))
            else:
                self.bot.send_photo(
                    user_id,
                    open(send_img, 'rb'),
                    caption="<b>Comment:</b> <i>%s</i>" % self.cleanhtml(comment),
                    parse_mode='HTML'
                )

        except Exception as exc:
            try:
                logger.error(exc, exc_info=True)
                if 'blocked' in str(exc):
                    self.send_message(self.group_id,
                                      "<a href='tg://user?id=%s'>User</a> <b>needs to unblock the bot in order to check their balance!</b>" % user_id,
                                      parse_mode='HTML')
            except Exception as exc:
                logger.error(exc, exc_info=True)

    def withdraw_image(self, user_id, amount, address, msg=None):
        try:
            im = Image.open("images/withdraw_template.png")

            d = ImageDraw.Draw(im)
            location_transfer = (256, 21)
            location_amount = (276, 45)
            location_addess = (256, 65)

            d.text(location_transfer, "Transaction transfer", font=regular,
                   fill='#000000')
            d.text(location_amount, "%s Firo" % amount, font=bold, fill='#000001')
            d.text(location_addess, "to %s..." % address[:8], font=bold,
                   fill='#000000')
            image_name = 'withdraw.png'
            im.save(image_name)
            self.bot.send_photo(
                user_id,
                open(image_name, 'rb'),
                caption=f'{msg}'
            )
        except Exception as exc:
            logger.error(exc, exc_info=True)

    def create_wallet_image(self, public_address):
        try:
            im = Image.open("images/create_wallet_template.png")

            d = ImageDraw.Draw(im)
            location_transfer = (258, 32)

            d.text(location_transfer, "Wallet created", font=bold,
                   fill='#000000')
            image_name = 'create_wallet.png'
            im.save(image_name)
            self.bot.send_photo(
                self.user_id,
                open(image_name, 'rb'),
                caption=dictionary['welcome'] % public_address,
                parse_mode='HTML',
                timeout=200
            )
        except Exception as exc:
            logger.error(exc, exc_info=True)

    def withdraw_failed_image(self, user_id):
        try:
            im = Image.open("images/withdraw_failed_template.png")

            d = ImageDraw.Draw(im)
            location_text = (230, 52)

            d.text(location_text, "Withdraw failed", font=bold, fill='#000000')

            image_name = 'withdraw_failed.png'
            im.save(image_name)
            self.bot.send_photo(
                user_id,
                open(image_name, 'rb'),
                dictionary['withdrawal_failed'],
                parse_mode='HTML'
            )
        except Exception as exc:
            logger.error(exc, exc_info=True)

    def insufficient_balance_image(self):
        try:
            im = Image.open("images/insufficient_balance_template.png")

            d = ImageDraw.Draw(im)
            location_text = (230, 62)

            d.text(location_text, "Insufficient Balance", font=bold, fill='#000000')

            image_name = 'insufficient_balance.png'
            im = im.convert("RGB")
            im.save(image_name)
            try:
                self.bot.send_photo(
                    self.user_id,
                    open(image_name, 'rb'),
                    caption=dictionary['incorrect_balance'] % "{0:.8f}".format(
                        float(self.balance_in_firo)),
                    parse_mode='HTML'
                )
            except Exception as exc:
                logger.error(exc, exc_info=True)
        except Exception as exc:
            logger.error(exc, exc_info=True)

    def red_envelope_catched(self, amount):
        try:
            im = Image.open("images/red_envelope_catched.png")

            d = ImageDraw.Draw(im)
            location_transfer = (236, 35)
            location_amount = (256, 65)
            location_addess = (205, 95)

            d.text(location_transfer, "You caught", font=bold, fill='#000000')
            d.text(location_amount, "%s Firo" % amount, font=bold, fill='#f72c56')
            d.text(location_addess, "FROM A RED ENVELOPE", font=regular, fill='#000000')
            image_name = 'catched.png'
            im.save(image_name)
            try:
                self.bot.send_photo(
                    self.user_id,
                    open(image_name, 'rb')
                )
            except Exception as exc:
                logger.error(exc, exc_info=True)
        except Exception as exc:
            logger.error(exc, exc_info=True)

    def red_envelope_created(self, first_name, envelope_id):
        im = Image.open("images/red_envelope_created.png")

        d = ImageDraw.Draw(im)
        location_who = (230, 35)
        location_note = (256, 70)

        d.text(location_who, "%s CREATED" % first_name, font=bold, fill='#000000')
        d.text(location_note, "A RED ENVELOPE", font=bold,
               fill='#f72c56')
        image_name = 'created.png'
        im.save(image_name)
        try:
            response = self.bot.send_photo(
                self.group_id,
                open(image_name, 'rb'),
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton(
                        text='Catch Firo✋',
                        callback_data='catch_envelope|%s' % envelope_id
                    )]]
                )
            )
            return response['message_id']
        except Exception as exc:
            logger.error(exc, exc_info=True)
            return 0

    def red_envelope_ended(self):
        im = Image.open("images/red_envelope_ended.png")

        d = ImageDraw.Draw(im)
        location_who = (256, 41)
        location_note = (306, 75)

        d.text(location_who, "RED ENVELOPE", font=bold, fill='#000000')
        d.text(location_note, "ENDED", font=bold, fill='#f72c56')
        image_name = 'ended.png'
        im.save(image_name)
        try:
            self.bot.send_photo(
                self.user_id,
                open(image_name, 'rb'),
            )
        except Exception as exc:
            logger.error(exc, exc_info=True)

    def incorrect_parametrs_image(self):
        try:
            im = Image.open("images/incorrect_parametrs_template.png")

            d = ImageDraw.Draw(im)
            location_text = (230, 62)

            d.text(location_text, "Incorrect parameters", font=bold,
                   fill='#000000')

            image_name = 'incorrect_parametrs.png'
            im = im.convert("RGB")
            im.save(image_name)
            self.bot.send_photo(
                self.user_id,
                open(image_name, 'rb'),
                caption=dictionary['incorrect_parametrs'],
                parse_mode='HTML'
            )
        except Exception as exc:
            logger.error(exc, exc_info=True)

    def create_red_envelope(self, amount):
        try:
            amount = to_decimal(amount)

            if amount < Decimal('0.001'):
                self.incorrect_parametrs_image()
                return

            store_amount = decimal_to_store(amount)

            # Atomic deduct: only succeeds if balance is sufficient
            user = self.col_users.find_one_and_update(
                {"_id": self.user_id, "Balance": {"$gte": store_amount}},
                {"$inc": {"Balance": -store_amount}},
                return_document=ReturnDocument.AFTER
            )
            if not user:
                self.insufficient_balance_image()
                return

            envelope_id = str(uuid.uuid4())[:8]
            msg_id = self.red_envelope_created(self.first_name[:8], envelope_id)

            try:
                self.col_envelopes.insert_one(
                    {
                        "_id": envelope_id,
                        "amount": store_amount,
                        "remains": store_amount,
                        "group_id": self.group_id,
                        "group_username": self.group_username,
                        "group_type": self.message.chat['type'],
                        "creator_id": self.user_id,
                        "msg_id": msg_id,
                        "takers": [],
                        "taker_ids": [],
                        "created_at": int(datetime.datetime.now().timestamp())
                    }
                )
            except Exception as insert_exc:
                logger.error(insert_exc, exc_info=True)
                envelope_exists = self.col_envelopes.find_one({"_id": envelope_id}, {"_id": 1}) is not None
                if envelope_exists:
                    return
                self.send_to_logs(
                    "Red envelope creation outcome unknown\n"
                    f"user_id={self.user_id} envelope_id={envelope_id} amount={store_amount}"
                )
                self.send_message(
                    self.user_id,
                    "<b>Red envelope creation outcome is temporarily unknown. Please check before retrying.</b>",
                    parse_mode='HTML'
                )
                return

        except Exception as exc:
            self.incorrect_parametrs_image()
            logger.error(exc, exc_info=True)

    def catch_envelope(self, envelope_id):
        try:
            envelope = self.col_envelopes.find_one({"_id": envelope_id})
            if envelope is None:
                self.insufficient_balance_image()
                return

            if 'taker_ids' not in envelope:
                existing_taker_ids = [item[0] for item in envelope.get('takers', []) if isinstance(item, list) and item]
                self.col_envelopes.update_one(
                    {"_id": envelope_id, "taker_ids": {"$exists": False}},
                    {"$set": {"taker_ids": existing_taker_ids}}
                )
                if existing_taker_ids:
                    envelope['taker_ids'] = existing_taker_ids

            _is_ended = to_decimal(envelope['remains']) == 0
            _is_user_catched = self.user_id in envelope.get('taker_ids', [])

            if _is_user_catched:
                self.answer_call_back(text="❗️You have already caught Firo from this envelope❗️",
                                      query_id=self.new_message.callback_query.id)
                return

            if _is_ended:
                self.answer_call_back(text="❗RED ENVELOPE ENDED❗️",
                                      query_id=self.new_message.callback_query.id)
                self.red_envelope_ended()
                self.delete_tg_message(self.group_id, self.message.message_id)
                return

            remains = to_decimal(envelope['remains'])
            minimal_amount = Decimal('0.001')
            if remains <= minimal_amount:
                catch_amount = remains
            else:
                if len(envelope['takers']) < 5:
                    catch_amount = to_decimal(random.uniform(float(minimal_amount), float(remains / 2)))
                else:
                    catch_amount = to_decimal(random.uniform(float(minimal_amount), float(remains)))

            store_catch = decimal_to_store(catch_amount)

            taker_entry = [self.user_id, store_catch]
            claim_marker = f"{envelope_id}:{self.user_id}"
            updated_envelope = self.col_envelopes.find_one_and_update(
                {
                    "_id": envelope_id,
                    "remains": {"$gte": store_catch},
                    "taker_ids": {"$ne": self.user_id}
                },
                {
                    "$push": {
                        "takers": taker_entry
                    },
                    "$addToSet": {
                        "taker_ids": self.user_id
                    },
                    "$inc": {
                        "remains": -store_catch
                    }
                },
                return_document=ReturnDocument.AFTER
            )

            if not updated_envelope:
                latest_envelope = self.col_envelopes.find_one({"_id": envelope_id}) or {}
                if self.user_id in latest_envelope.get('taker_ids', []):
                    self.answer_call_back(text="❗️You have already caught Firo from this envelope❗️",
                                          query_id=self.new_message.callback_query.id)
                else:
                    self.answer_call_back(text="❗RED ENVELOPE ENDED❗️",
                                          query_id=self.new_message.callback_query.id)
                return

            try:
                user_update = self.col_users.update_one(
                    {"_id": self.user_id, "EnvelopeClaims": {"$ne": claim_marker}},
                    {
                        "$inc": {"Balance": store_catch},
                        "$addToSet": {"EnvelopeClaims": claim_marker}
                    }
                )
                if user_update.matched_count != 1:
                    already_credited = self.col_users.find_one(
                        {"_id": self.user_id, "EnvelopeClaims": claim_marker},
                        {"_id": 1}
                    ) is not None
                    if not already_credited:
                        raise RuntimeError("Envelope taker account disappeared during claim")
            except Exception as credit_exc:
                logger.error(credit_exc, exc_info=True)
                already_credited = self.col_users.find_one(
                    {"_id": self.user_id, "EnvelopeClaims": claim_marker},
                    {"_id": 1}
                ) is not None
                if not already_credited:
                    self.send_to_logs(
                        "Envelope claim credit outcome unknown\n"
                        f"user_id={self.user_id} envelope_id={envelope_id} amount={store_catch}"
                    )
                    self.answer_call_back(
                        text="❗Claim is being reconciled. Please check your balance shortly❗️",
                        query_id=self.new_message.callback_query.id
                    )
                    return

            try:
                if envelope['group_username'] != "None":
                    msg_text = '<i><a href="tg://user?id=%s">%s</a> caught %s Firo from a <a href="https://t.me/%s/%s">RED ENVELOPE</a></i>' % (
                        self.user_id,
                        self.first_name,
                        "{0:.8f}".format(catch_amount),
                        envelope['group_username'],
                        envelope['msg_id']
                    )
                else:
                    msg_text = '<i><a href="tg://user?id=%s">%s</a> caught %s Firo from a RED ENVELOPE</i>' % (
                        self.user_id,
                        self.first_name,
                        "{0:.8f}".format(catch_amount),
                    )
                self.send_message(
                    envelope['group_id'],
                    text=msg_text,
                    disable_web_page_preview=True,
                    parse_mode='HTML'
                )
            except Exception as exc:
                logger.error(exc, exc_info=True)

            self.answer_call_back(text="✅YOU CAUGHT %s Firo from ENVELOPE✅️" % catch_amount,
                                  query_id=self.new_message.callback_query.id)
            self.red_envelope_catched("{0:.8f}".format(catch_amount))

        except Exception as exc:
            self.incorrect_parametrs_image()
            logger.error(exc, exc_info=True)

    def delete_tg_message(self, user_id, message_id):
        try:
            self.bot.delete_message(user_id, message_id=message_id)
        except Exception:
            pass

    def answer_call_back(self, text, query_id):
        try:
            self.bot.answer_callback_query(
                query_id,
                text=text,
                show_alert=True
            )
        except Exception as exc:
            logger.error(exc, exc_info=True)

    def auth_user(self):
        try:
            if self.firo_address is None:
                public_address = self.wallet_api.create_user_wallet()
                if not self._is_verified:
                    self.send_message(
                        self.user_id,
                        WELCOME_MESSAGE,
                        parse_mode='html'
                    )

                    self.col_users.update_one(
                        {
                            "_id": self.user_id
                        },
                        {
                            "$set":
                                {
                                    "IsVerified": True,
                                    "Address": public_address,
                                    "Balance": 0.0,
                                    "Locked": 0.0,
                                    "IsWithdraw": False
                                }
                        }, upsert=True
                    )
                    self.create_wallet_image(public_address)


                else:
                    self.col_users.update_one(
                        {
                            "_id": self.user_id
                        },
                        {
                            "$set":
                                {
                                    "_id": self.user_id,
                                    "first_name": self.first_name,
                                    "username": self.username,
                                    "IsVerified": True,
                                    "JoinDate": datetime.datetime.now(),
                                    "Address": public_address,
                                    "Balance": 0.0,
                                    "Locked": 0.0,
                                    "IsWithdraw": False,
                                }
                        }, upsert=True
                    )

                    self.send_message(
                        self.user_id,
                        WELCOME_MESSAGE,
                        parse_mode='html',
                    )
                    self.create_wallet_image(public_address)

            else:
                self.col_users.update_one(
                    {
                        "_id": self.user_id
                    },
                    {
                        "$set":
                            {
                                "IsVerified": True,
                            }
                    }, upsert=True
                )
                self.send_message(
                    self.user_id,
                    WELCOME_MESSAGE,
                    parse_mode='html',
                )
        except Exception as exc:
            logger.error(exc, exc_info=True)

    def create_qr_code(self):
        try:
            url = pyqrcode.create(self.firo_address[0])
            url.png('qrcode.png', scale=6, module_color="#000000",
                    background="#d8e4ee")
            time.sleep(0.5)
            self.bot.send_photo(
                self.user_id,
                open('qrcode.png', 'rb'),
                parse_mode='HTML'
            )
        except Exception as exc:
            logger.error(exc, exc_info=True)

    def cleanhtml(self, string_html):
        cleanr = re.compile('<.*?>')
        cleantext = re.sub(cleanr, '', string_html)
        return cleantext

    def send_message(self, user_id, text, parse_mode=None, disable_web_page_preview=None, reply_markup=None):
        try:
            response = self.bot.send_message(
                user_id,
                text,
                parse_mode=parse_mode,
                disable_web_page_preview=disable_web_page_preview,
                reply_markup=reply_markup
            )
            return response
        except Exception as exc:
            logger.error(exc, exc_info=True)


def main():
    try:
        TipBot(wallet_api)

    except Exception as e:
        logger.error(e, exc_info=True)


if __name__ == '__main__':
    main()
