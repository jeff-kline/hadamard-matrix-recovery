#!/bin/sh
set -eu
cd "$(dirname "$0")"
py=../.venv/bin/python
"$py" -B -c 'import sys; assert sys.prefix != sys.base_prefix and __debug__ and sys.version_info >= (3, 10); print(sys.version)'
out=$(mktemp)
trap 'rm -f "$out"' EXIT
"$py" -B certify.py
"$py" -B R.independent.py
"$py" -B bracket.py > "$out"
cmp "$out" bracket.log
tail -1 "$out"
"$py" -B tailcheck.py
"$py" -B channels.py > "$out"
cmp "$out" channels.log
tail -2 "$out"
"$py" -B channels.py gaussian > "$out"
cmp "$out" gaussian.log
tail -1 "$out"
"$py" -B F.recheck.py
"$py" -B sign_bound.py
for test in check descent diagrams; do
  "$py" -B "flips/$test.py" > "$out"
  cmp "$out" "flips/$test.log"
  cat "$out"
done
"$py" -B sparse.py
