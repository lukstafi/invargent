#!/usr/bin/env python3
"""Compare two InvarGenT `-check_log` SMT-LIB transcripts answer by answer.

Pairs two transcripts written by `src/Smt.ml` (`-check_log <file>`) by
1-based `(session, obligation)` index and prints every obligation whose
solver answer differs, along with any extra or missing sessions or
obligations.

Transcript boundary (closed allowlist of line prefixes written by `Smt.ml`):
- `(reset)` starts a new solver session.
- `(push` and `(pop` delimit obligation scopes; nested pushes are tracked
  inside the enclosing top-level obligation scope.
- `(assert ` lines inside a scope are kept for display when an obligation
  differs.
- `(check-sat)` and `(check-sat-using ` start a query step inside a scope.
- `(get-info :reason-unknown)` attaches the following reply to the most
  recent query step as its unknown reason.
- `; -> ` and `; diagnostic: ` supply the solver's reply to the preceding
  query step or `:reason-unknown` query; `; diagnostic: ` lines outside a
  query (such as startup handshake failures) are recorded on the enclosing
  session and compared too.
- Every other line (`(set-option ...)`, `(declare-...)`, `(define-fun ...)`,
  `(echo "ready")`, blank lines, other `;` comments) is ignored for pairing.

Fail-closed scope checks: an unmatched `(pop` or an unclosed `(push` at
`(reset)` or EOF exits with status 2. A `(check-sat...)` with no reply
before the next command, `(pop`, or EOF is recorded as `<no answer>` so a
truncated transcript still surfaces as a difference.

Deliberately out of scope: parsing general multi-line SMT-LIB S-expressions,
comparing assertion formulas modulo alpha-renaming, comparing solver options
or resource limits, and invoking any SMT solver.

Exit codes:
  0  all sessions and obligations match in count and answer
  1  one or more obligations differ in answer, or session/obligation counts differ
  2  usage, I/O, or malformed-scope error
"""

import argparse
from dataclasses import dataclass, field
import sys
from typing import List, Optional, Tuple


@dataclass
class CheckStep:
    line: int
    command: str
    answer: Optional[str] = None
    reason: Optional[str] = None
    diagnostic: Optional[str] = None

    def verdict(self, *, include_reason: bool = True) -> str:
        if self.diagnostic is not None:
            return f"diagnostic: {self.diagnostic}"
        if self.answer is None:
            return "<no answer>"
        if include_reason and self.reason is not None:
            return f"{self.answer} ({self.reason})"
        return self.answer


@dataclass
class Obligation:
    session: int
    index: int
    start_line: int
    assertions: List[str] = field(default_factory=list)
    steps: List[CheckStep] = field(default_factory=list)

    def final_verdict(self, *, include_reason: bool = True) -> str:
        if not self.steps:
            return "<no check-sat>"
        return self.steps[-1].verdict(include_reason=include_reason)

    def all_verdicts(self, *, include_reason: bool = True) -> Tuple[str, ...]:
        if not self.steps:
            return ("<no check-sat>",)
        return tuple(step.verdict(include_reason=include_reason) for step in self.steps)

    def commands(self) -> Tuple[str, ...]:
        return tuple(step.command for step in self.steps)


@dataclass
class Session:
    index: int
    start_line: int
    obligations: List[Obligation] = field(default_factory=list)
    diagnostics: List[Tuple[int, str]] = field(default_factory=list)


def _is_check_cmd(line: str) -> bool:
    return line == "(check-sat)" or line.startswith("(check-sat-using ")


def _is_push(line: str) -> bool:
    return line == "(push)" or line.startswith("(push ")


def _is_pop(line: str) -> bool:
    return line == "(pop)" or line.startswith("(pop ")


def parse_transcript(lines: List[str], *, path: str = "<input>") -> List[Session]:
    """Parse `-check_log` lines into sessions of top-level `(push)` scopes."""
    sessions: List[Session] = []
    current_session: Optional[Session] = None
    current_ob: Optional[Obligation] = None
    depth = 0
    awaiting: Optional[str] = None  # None | "check" | "reason"

    def ensure_session(lineno: int) -> Session:
        nonlocal current_session
        if current_session is None:
            current_session = Session(index=len(sessions) + 1, start_line=lineno)
            sessions.append(current_session)
        return current_session

    for lineno, raw in enumerate(lines, 1):
        line = raw.strip()
        if not line:
            continue

        if line.startswith("; -> "):
            payload = line[5:]
            if current_ob is not None and current_ob.steps:
                if awaiting == "check":
                    current_ob.steps[-1].answer = payload
                elif awaiting == "reason":
                    current_ob.steps[-1].reason = payload
            awaiting = None
            continue

        if line.startswith("; diagnostic: "):
            payload = line[14:]
            if current_ob is not None and current_ob.steps and awaiting in ("check", "reason"):
                current_ob.steps[-1].diagnostic = payload
            else:
                sess = ensure_session(lineno)
                sess.diagnostics.append((lineno, payload))
            awaiting = None
            continue

        if line.startswith(";"):
            continue

        # Any non-comment command ends an unfulfilled wait for a reply.
        awaiting = None

        if line == "(reset)":
            if depth != 0:
                raise ValueError(
                    f"{path}:{lineno}: (reset) inside unclosed (push) scope "
                    f"(opened at line {current_ob.start_line if current_ob else lineno})"
                )
            current_session = Session(index=len(sessions) + 1, start_line=lineno)
            sessions.append(current_session)
            continue

        if _is_push(line):
            sess = ensure_session(lineno)
            if depth == 0:
                current_ob = Obligation(
                    session=sess.index,
                    index=len(sess.obligations) + 1,
                    start_line=lineno,
                )
                sess.obligations.append(current_ob)
            depth += 1
            continue

        if _is_pop(line):
            if depth == 0:
                raise ValueError(f"{path}:{lineno}: unmatched {line}")
            depth -= 1
            if depth == 0:
                current_ob = None
            continue

        if current_ob is not None:
            if line.startswith("(assert "):
                current_ob.assertions.append(line)
            elif _is_check_cmd(line):
                current_ob.steps.append(CheckStep(line=lineno, command=line))
                awaiting = "check"
            elif line == "(get-info :reason-unknown)":
                if current_ob.steps:
                    awaiting = "reason"

    if depth != 0:
        raise ValueError(
            f"{path}: unclosed (push) scope at EOF "
            f"(opened at line {current_ob.start_line if current_ob else len(lines)})"
        )
    return sessions


def _snippet(text: str, limit: Optional[int]) -> str:
    if limit is None or len(text) <= limit:
        return text
    if limit <= 3:
        return text[:limit]
    return text[: limit - 3] + "..."


def _format_obligation_detail(
    ob: Obligation,
    *,
    all_steps: bool,
    include_reason: bool,
    compare_commands: bool,
    max_assert: Optional[int],
) -> str:
    if not ob.steps:
        detail = f"line {ob.start_line}: <no check-sat> [<none>]"
    elif all_steps or compare_commands:
        parts = [
            f"{step.verdict(include_reason=include_reason)} [{step.command}]"
            for step in ob.steps
        ]
        detail = f"line {ob.start_line}: " + " -> ".join(parts)
    else:
        verdict = ob.final_verdict(include_reason=include_reason)
        cmd = ob.steps[-1].command
        detail = f"line {ob.start_line}: {verdict} [{cmd}]"
    if ob.assertions:
        detail += f"\n      last assert: {_snippet(ob.assertions[-1], max_assert)}"
    return detail


def _format_diagnostics(diags: List[Tuple[int, str]]) -> str:
    if not diags:
        return "<none>"
    return "; ".join(f"line {lineno}: {msg}" for lineno, msg in diags)


def compare_sessions(
    left: List[Session],
    right: List[Session],
    *,
    left_label: str = "left",
    right_label: str = "right",
    all_steps: bool = True,
    include_reason: bool = True,
    compare_commands: bool = False,
    max_assert: Optional[int] = 160,
) -> List[str]:
    """Return human-readable difference lines between two parsed transcripts."""
    diffs: List[str] = []
    max_sessions = max(len(left), len(right))
    for s_idx in range(max_sessions):
        s_num = s_idx + 1
        if s_idx >= len(left):
            r_sess = right[s_idx]
            diffs.append(
                f"session {s_num}: missing in {left_label}; "
                f"{right_label} line {r_sess.start_line} has {len(r_sess.obligations)} obligation(s)"
            )
            continue
        if s_idx >= len(right):
            l_sess = left[s_idx]
            diffs.append(
                f"session {s_num}: {left_label} line {l_sess.start_line} has "
                f"{len(l_sess.obligations)} obligation(s); missing in {right_label}"
            )
            continue

        l_diags = [msg for _, msg in left[s_idx].diagnostics]
        r_diags = [msg for _, msg in right[s_idx].diagnostics]
        if l_diags != r_diags:
            diffs.append(
                f"session {s_num} diagnostics:\n"
                f"  {left_label}  {_format_diagnostics(left[s_idx].diagnostics)}\n"
                f"  {right_label} {_format_diagnostics(right[s_idx].diagnostics)}"
            )

        l_obs = left[s_idx].obligations
        r_obs = right[s_idx].obligations
        max_obs = max(len(l_obs), len(r_obs))
        for o_idx in range(max_obs):
            o_num = o_idx + 1
            if o_idx >= len(l_obs):
                r_ob = r_obs[o_idx]
                diffs.append(
                    f"session {s_num} obligation {o_num}: missing in {left_label}\n"
                    f"  {right_label} "
                    + _format_obligation_detail(
                        r_ob,
                        all_steps=all_steps,
                        include_reason=include_reason,
                        compare_commands=compare_commands,
                        max_assert=max_assert,
                    )
                )
                continue
            if o_idx >= len(r_obs):
                l_ob = l_obs[o_idx]
                diffs.append(
                    f"session {s_num} obligation {o_num}: missing in {right_label}\n"
                    f"  {left_label} "
                    + _format_obligation_detail(
                        l_ob,
                        all_steps=all_steps,
                        include_reason=include_reason,
                        compare_commands=compare_commands,
                        max_assert=max_assert,
                    )
                )
                continue

            l_ob = l_obs[o_idx]
            r_ob = r_obs[o_idx]
            if all_steps:
                l_key = l_ob.all_verdicts(include_reason=include_reason)
                r_key = r_ob.all_verdicts(include_reason=include_reason)
            else:
                l_key = (l_ob.final_verdict(include_reason=include_reason),)
                r_key = (r_ob.final_verdict(include_reason=include_reason),)
            cmd_diff = compare_commands and (l_ob.commands() != r_ob.commands())
            if l_key != r_key or cmd_diff:
                diffs.append(
                    f"session {s_num} obligation {o_num}:\n"
                    f"  {left_label}  "
                    + _format_obligation_detail(
                        l_ob,
                        all_steps=all_steps,
                        include_reason=include_reason,
                        compare_commands=compare_commands,
                        max_assert=max_assert,
                    )
                    + "\n"
                    f"  {right_label} "
                    + _format_obligation_detail(
                        r_ob,
                        all_steps=all_steps,
                        include_reason=include_reason,
                        compare_commands=compare_commands,
                        max_assert=max_assert,
                    )
                )
    return diffs


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Pair two InvarGenT -check_log transcripts by session and obligation "
            "and print every query whose answer differs."
        )
    )
    parser.add_argument("left", help="first -check_log transcript (.smt2)")
    parser.add_argument("right", help="second -check_log transcript (.smt2)")
    parser.add_argument(
        "--final-only",
        action="store_true",
        help="compare only the final query step of each obligation instead of every step",
    )
    parser.add_argument(
        "--ignore-reason",
        action="store_true",
        help="ignore (:reason-unknown ...) differences when both answers are unknown",
    )
    parser.add_argument(
        "--compare-commands",
        action="store_true",
        help="also report obligations whose check-sat commands differ even when answers match",
    )
    parser.add_argument(
        "--max-assert",
        type=int,
        default=160,
        help="maximum characters of the last (assert ...) to print (0 for unlimited, default 160)",
    )
    args = parser.parse_args(argv)
    if args.max_assert < 0:
        parser.error("--max-assert must be non-negative")
    max_assert = None if args.max_assert == 0 else args.max_assert

    try:
        with open(args.left, encoding="utf-8") as f:
            left_lines = f.read().splitlines()
        with open(args.right, encoding="utf-8") as f:
            right_lines = f.read().splitlines()
        left_sessions = parse_transcript(left_lines, path=args.left)
        right_sessions = parse_transcript(right_lines, path=args.right)
    except (OSError, UnicodeDecodeError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    diffs = compare_sessions(
        left_sessions,
        right_sessions,
        left_label=args.left,
        right_label=args.right,
        all_steps=not args.final_only,
        include_reason=not args.ignore_reason,
        compare_commands=args.compare_commands,
        max_assert=max_assert,
    )
    total_left = sum(len(s.obligations) for s in left_sessions)
    total_right = sum(len(s.obligations) for s in right_sessions)
    if not diffs:
        print(
            f"All {total_left} obligation(s) across {len(left_sessions)} session(s) match."
        )
        return 0
    for block in diffs:
        print(block)
    print(
        f"{len(diffs)} difference(s) "
        f"({len(left_sessions)} session(s) / {total_left} obligation(s) vs "
        f"{len(right_sessions)} session(s) / {total_right} obligation(s))."
    )
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
