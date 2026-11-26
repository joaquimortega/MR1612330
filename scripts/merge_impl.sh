#!/usr/bin/env bash
# Squash-merge an implementation branch into main after checks.
# Usage: scripts/merge_impl.sh <task-name> "<commit message>"   (branch impl/<task-name>, worktree ../wt-bruna/<task-name>)
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"; cd "$root"
t="$1"; msg="$2"
echo "== files changed:"; git diff --stat main...impl/$t | tail -n +1
if git diff --name-only main...impl/$t | grep -qE '^(literature|fixed)'; then echo "REFUSED: branch touches literature/fixed"; exit 1; fi
git merge -q --squash impl/$t
git commit -q -m "$msg

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01EGoLKxVegoiYS5nvYmAAbF"
[ -f literature/brunadef2.tex ] || { echo "LITERATURE MISSING"; exit 1; }
lake build BrunaOrtegaCerda 2>&1 | grep -v "declaration uses .sorry." | grep -iE "warning|error" | head -5 || true
lake build BrunaOrtegaCerda 2>&1 | tail -1
python3 scripts/check_statements.py scaffold-reviewed . | tail -1
git worktree remove --force ../wt-bruna/$t && git branch -D impl/$t >/dev/null
echo "remaining sorries: $(grep -r --include=*.lean -c sorry BrunaOrtegaCerda | awk -F: '{s+=$2} END {print s}')"
