#!/usr/bin/env python3
"""Lean ビルドの完全ログを保存し、要求された情報だけを表示する。"""

import argparse
import fcntl
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


ANSI = re.compile(r"\x1b\[[0-?]*[ -/]*[@-~]")
# Lake の severity prefix と、Lean を直接起動した場合の位置付き診断。
DIAGNOSTIC = re.compile(r"^(error|warning|info|trace):|^.*?:\d+:\d+: (error|warning|info):")
BOUNDARY = re.compile(r"^(?:[✔✖⚠ℹ]|Build completed|Some required targets|error: build failed)")
ROOT = Path(__file__).resolve().parent.parent
LOG = ROOT / "__build.log"


def diagnostics():
    """ログを逐次走査する。診断本文の大きさに比例するメモリは使わない。"""
    with LOG.open(encoding="utf-8", errors="replace") as source:
        active = None
        for number, raw in enumerate(source, 1):
            line = ANSI.sub("", raw).rstrip("\r\n")
            match = DIAGNOSTIC.match(line)
            if match or BOUNDARY.match(line):
                active = None
            if match:
                kind = match.group(1) or match.group(2)
                if kind in ("error", "warning"):
                    active = kind
                    yield kind, number, line, True
                    continue
            if active:
                yield active, number, line, False


def show_diagnostics(kind, limit, max_lines):
    if not LOG.exists():
        print("STATUS=IDLE")
        return 0
    count = lines = 0
    for severity, number, line, first in diagnostics():
        if severity != kind:
            continue
        if first:
            count += 1
        if count > limit or lines >= max_lines:
            print(f"TRUNCATED=true LOG={LOG}:{number}")
            return 0
        if first:
            print(f"LOG={LOG}:{number}")
        # 一行だけで巨大な項が表示されても出力を制限する。
        print(line[:1000] + (" ... [line truncated]" if len(line) > 1000 else ""))
        lines += 1
    if count == 0:
        print(f"{kind.upper()}S=0")
    return 0


def positive(value):
    number = int(value)
    if number < 1:
        raise argparse.ArgumentTypeError("must be positive")
    return number


def main():
    parser = argparse.ArgumentParser(
        prog="lean-build.sh --agent",
        description="Synchronous build: save stdout/stderr; print only the result. "
                    "Run from lean/dk_math. Requires Python 3 and Unix flock.",
        epilog="Unrecognized arguments are passed to Lake unchanged. "
               "Use -- before Lake arguments that conflict with agent options.",
    )
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--errors", action="store_true", help="read latest error blocks")
    action.add_argument("--warnings", action="store_true", help="read latest warning blocks")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--test", "-T", action="store_true", help="run lake test")
    mode.add_argument("--check", "-C", action="store_true", help="run verbose lake build")
    parser.add_argument("--limit", type=positive, default=5, help="maximum diagnostic blocks (default: 5)")
    parser.add_argument("--max-lines", type=positive, default=80, help="maximum diagnostic lines (default: 80)")
    # -- より後は agent オプションとして解釈しない。
    arguments = sys.argv[1:]
    if "--" in arguments:
        separator = arguments.index("--")
        options, targets = parser.parse_known_args(arguments[:separator])
        targets += arguments[separator + 1:]
    else:
        options, targets = parser.parse_known_args(arguments)
    if Path.cwd().resolve() != ROOT:
        parser.error(f"run from {ROOT}")
    if options.errors or options.warnings:
        if targets or options.test or options.check:
            parser.error("diagnostic queries cannot be combined with build arguments")
    state = ROOT / ".build-agent"
    state.mkdir(exist_ok=True)
    with (state / "build.lock").open("a") as lock:
        try:
            # 診断参照もロックし、書き込み途中や世代交代中のログを読まない。
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("STATUS=BUSY")
            return 75
        if options.errors or options.warnings:
            return show_diagnostics("error" if options.errors else "warning",
                                    options.limit, options.max_lines)
        for suffix, destination in ((".1", ".2"), ("", ".1")):
            source = Path(str(LOG) + suffix)
            if source.exists():
                shutil.copyfile(source, str(LOG) + destination)
        if options.check:
            command = ["lake", "build", "-v", "--no-ansi", "--log-level=info"]
        else:
            command = ["lake", "--quiet", "--no-ansi", "test" if options.test else "build"]
        started = time.monotonic()
        with LOG.open("wb") as output:
            try:
                # シェルや既存のフィルタを介さず、両出力を完全に保存する。
                child = subprocess.Popen(command + targets, stdout=output, stderr=subprocess.STDOUT)
                try:
                    code = child.wait()
                except KeyboardInterrupt:
                    child.send_signal(2)
                    child.wait()
                    code = 130
            except OSError as error:
                output.write(f"error: {error}\n".encode())
                code = 127 if isinstance(error, FileNotFoundError) else 126
        if code < 0:
            code = 128 - code
        counts = {"error": 0, "warning": 0}
        for kind, _, _, first in diagnostics():
            counts[kind] += int(first)
        print("STATUS=" + ("SUCCESS" if code == 0 else "FAILED"))
        print(f"EXIT_CODE={code}")
        print(f"ELAPSED={time.monotonic() - started:.2f}s")
        print(f"ERRORS={counts['error']}")
        print(f"WARNINGS={counts['warning']}")
        if code or counts["warning"]:
            print(f"LOG={LOG}")
        return code


if __name__ == "__main__":
    try:
        sys.exit(main())
    except OSError as error:
        print(f"STATUS=ERROR\nMESSAGE={error}", file=sys.stderr)
        sys.exit(74)
