"""The test that E1's and E2's recorded regeneration commands keep every flag (#1054).

Each tool writes the command that reproduces its results by hand, flag by flag. A flag added to the
parser alone would leave no trace there, and the replay would silently read other inputs. The check
below walks the parser instead of a list of known flags, so a new flag is tested when it is added.
"""

from __future__ import annotations

import argparse
from collections.abc import Callable
import shlex
import unittest


def _words_setting(action: argparse.Action) -> list[str]:
    """Command-line words that give the flag a value other than its default."""
    flag = action.option_strings[-1]
    if action.nargs == 0:
        return [flag]
    if action.choices is not None:
        return [flag, next(str(c) for c in action.choices if c != action.default)]
    # A flag that validates its number has a type of its own, but still a numeric default.
    if action.type in (int, float) or isinstance(action.default, (int, float)):
        whole = action.type is int or (
            action.type is not float and isinstance(action.default, int))
        # The fraction has more digits than "%g" prints.
        step = 1 if whole else 1 / 3
        return [flag, str((action.default or 0) + step)]
    # Absolute, because the commands record resolved paths. The space and the quote test quoting.
    return [flag, f"/no such directory/user's {action.dest}"]


def check_flags_recorded(
    case: unittest.TestCase,
    parser: argparse.ArgumentParser,
    command: Callable[[argparse.Namespace], str],
    script: str,
    *,
    read_only_with: dict[str, list[str]],
    not_replayed: set[str],
) -> None:
    """Require the command recorded for each flag to parse back to the arguments of the run.

    `read_only_with` gives, for a flag that only some runs read, the words that select such a run.
    `not_replayed` lists the flags the command may leave out.
    """
    flags = {action.option_strings[-1] for action in parser._actions}
    case.assertLessEqual(not_replayed | read_only_with.keys(), flags, "the parser lacks a listed flag")
    for action in parser._actions:
        flag = action.option_strings[-1]
        if flag in not_replayed:
            continue
        with case.subTest(flag=flag):
            mode = read_only_with.get(flag, [])
            args = parser.parse_args([*mode, *_words_setting(action)])
            case.assertNotEqual(
                getattr(args, action.dest), getattr(parser.parse_args(mode), action.dest),
                f"{flag} was tested with its default value",
            )
            words = shlex.split(command(args))
            replayed = parser.parse_args(words[words.index(script) + 1:])
            case.assertEqual(replayed, args, f"the recorded command loses {flag}")
