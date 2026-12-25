#!/usr/bin/env bash
# Run in a CI checkout with the pinned Lean toolchain.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/{declared,requested,report,build}; rmdir "$tmp"' EXIT
export LC_ALL=C

if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|implemented_by)([^[:alnum:]_]|$)' \
  HadamardRecovery.lean HadamardRecovery/*.lean HadamardRecoveryAudit.lean; then
  echo 'Disallowed proof shortcut or declaration' >&2
  exit 1
fi
awk '$1 == "theorem" {print $2}' HadamardRecovery/*.lean | sort > "$tmp/declared"
awk '$1 == "#print" && $2 == "axioms" {sub(/^HadamardRecovery\./, "", $3); print $3}' \
  HadamardRecoveryAudit.lean | sort > "$tmp/requested"
test -s "$tmp/declared"
diff -u "$tmp/declared" "$tmp/requested"
if [[ "$#" == 1 && "$1" == --inventory-only ]]; then
  echo "Static inventory only. $(wc -l < "$tmp/declared") theorem statements. Lean has not run."
  exit 0
fi

lake build HadamardRecovery 2>&1 | tee "$tmp/build"
lake env lean HadamardRecoveryAudit.lean 2>&1 | tee "$tmp/report"
if grep -Ei '(warning|error):' "$tmp/build" "$tmp/report"; then exit 1; fi
# Audit all printed lists, even when the pretty-printer wraps a line.
awk -v expected="$(wc -l < "$tmp/declared")" '
  /does not depend on any axioms/ { count++; next }
  /depends on axioms:/ { sub(/^.*depends on axioms:[[:space:]]*/, ""); active=1; count++ }
  active {
    last = index($0, "]")
    gsub(/[][[:space:]]/, "")
    k=split($0, names, ",")
    for (i=1; i<=k; ++i)
      if (names[i] != "" && names[i] !~ /^(propext|Classical\.choice|Quot\.sound)$/) {
        print "Unexpected axiom", names[i]; bad=1
      }
    if (last) active=0
  }
  END { if (bad || active || count != expected) exit 1; print count, "axiom reports checked" }
' "$tmp/report"
