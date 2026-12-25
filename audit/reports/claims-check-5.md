Verdict: CLEAN

# Claims check 5: the passages added in commit 751267f

No MUST FIX or SHOULD FIX items. Every changed sentence is SUPPORTED. Checked with gh, git and grep; nothing was rebuilt or replayed locally.

## VERIFICATION.md

| Claim | Mark | Evidence |
| --- | --- | --- |
| On 25 December 2026 (UTC) the check workflow ran `make verify` and `make check` in GitHub Actions on `b909e1e`, run 51721445080 | SUPPORTED | Run view: workflow `check`, event `workflow_dispatch`, head `b909e1e3c1a3…`, created 2026-12-25T04:03:23Z, conclusion success. Both make steps succeeded. |
| Python 3.12.3 on Ubuntu 24.04 | SUPPORTED | Log: `Python 3.12.3`; image `ubuntu-24.04` (24.04.5 LTS); workflow has `runs-on: ubuntu-24.04`. |
| Every manifest entry matched | SUPPORTED | 56 `: OK` lines in the "Verify the manifest" step; the manifest has 56 entries. |
| Every regenerated log was byte-identical to its recorded copy | SUPPORTED | `check.sh` runs under `set -eu` and applies `cmp` to all six recorded logs (bracket, channels, gaussian, flips check, descent, diagrams). The step ran through to the final `sparse.py` OK lines and succeeded. |
| Every check passed | SUPPORTED | PASS, verified and OK lines in the log; run conclusion success. |
| Later commits change only records, not the scripts or logs | SUPPORTED | The only commit after `b909e1e` is `751267f` (ADMISSION.md, VERIFICATION.md, MANIFEST.sha256). `git diff --stat b909e1e 751267f -- verification paper Makefile .github` is empty. Recheck if a script, log or source changes before the tag. |

## ADMISSION.md

| Claim | Mark | Evidence |
| --- | --- | --- |
| R1 PENDING (tag, archive, DOI) | SUPPORTED | The check run is done; the repository has 0 tags and 0 releases. |
| A GitHub Actions run replayed the calculations on the candidate | SUPPORTED | Run 51721445080 on `b909e1e`; the later commit is records only. |
| Public since 24 December 2026 | SUPPORTED | `gh repo view`: PUBLIC. The events API gives a PublicEvent at 2026-12-24T21:09:26Z, the same second as `createdAt`. |
| Before it was made public it was recreated with a fresh history beginning with this candidate; earlier history not carried over | SUPPORTED, within limits | The root commit is `c2650a3`, "Release candidate for version 1.0.0". The GitHub data checked does not show how long, if at all, the recreated repository was private (PublicEvent time equals creation time). The sentence claims no interval. |

## Other statements of "private" or "pending"

No sentence in ADMISSION.md, VERIFICATION.md or README.md still calls the repository private or the replay pending. The remaining uses are correct: the "earlier private history" (VERIFICATION.md), the "earlier private development history" (ADMISSION.md), and the PENDING gates for the final rerun, tag, archive and DOI. README's "It has no tag, archive or DOI" is true.

## Edits

None required.

OPTIONAL (VERIFICATION.md), so that the sentence cannot go stale:
replace `Later commits change only records, not the scripts or logs.`
with `The commits after it, up to the one that added this sentence, change only records, not the scripts or logs.`

## Notes, outside the changed sentences

- `751267f` is not pushed: public `main` is at `b909e1e`, so the public copy still says the repository is private and the replay is pending until the push.
- If this report is committed, add it to MANIFEST.sha256 (ADMISSION says the manifest lists the tracked files), refresh the ADMISSION.md hash if that file changes, and consider adding a fifth-check line under A1.
- The `lean` branch has a later run titled "Report the strict CI build of Proposition 1 and Corollary 3" (success). The "in progress" / "being developed" Lean sentences were not checked against that branch; revisit them before the freeze.
