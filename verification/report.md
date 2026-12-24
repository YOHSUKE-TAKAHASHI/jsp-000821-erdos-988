# Self-check report for JSP-000821 (Erdős Problem #988)

This is a self-check by the submitter. It is not an independent review.

**Overall verdict: verification passed, within the limits listed below.** The submitted proof at commit `4e7849fd978f2005de0f026840699c84372f4d27` builds from a clean checkout, uses only Lean's three standard axioms, and implies an independently written Lean statement of the original question.

| Question | Judgment | Evidence |
| --- | --- | --- |
| Does the proof address the original problem? | Yes, on the submitter's reading | `AuditBridge.lean` restates the question from Mathlib definitions and derives it from `Jsp000821.erdos_988` |
| Did the submitted commit pass the checks? | Yes | Run and logs below |
| Does it fully solve the original problem? | Yes, on the submitter's reading | No added hypotheses; coverage table below |
| Is the proof complete? | Yes | `[propext, Classical.choice, Quot.sound]` for all seven theorems; no `sorryAx` |

## What was checked

- Run: <https://github.com/YOHSUKE-TAKAHASHI/jsp-000821-erdos-988/actions/runs/51624441000>, 2026-12-24, about 16:27 UTC.
- Submitted proof: `4e7849fd978f2005de0f026840699c84372f4d27`.
- Supplement, checked separately: `Strengthened.lean` at `ce6169112aed768f6b965d29dff70b660eb5ef1e`. It is not part of the submitted proof commit.
- `Jsp000821.lean` has the same SHA-256 in both commits: `849dd9b9dbf34390db708549b110e282a69f377fb8ee8d10dfda4a8bb31b32ee`.
- Audit script: `skills/lean-verify/scripts/audit.py` from `TheJustinSunPrize/awards` at `f6ef7124a8569d2549c2614c6cf64e8da9b32d5e`.

## Results

| Check | Submitted proof | Supplement |
| --- | --- | --- |
| Clean `lake build` | Passed (8707 jobs) | Passed (8709 jobs, one linter warning about an unused tactic) |
| Axioms of the listed theorems | 7 of 7 standard only | 10 of 10 standard only |
| `audit.py run` | Exit code 0 (7 targets) | Exit code 0 (3 targets) |
| Kernel replay with `leanchecker` | Exit code 0 (`Jsp000821`) | Exit code 0 (`Strengthened`) |
| Independent statement (`AuditBridge.lean`) | Passed | Not applicable |
| Files unchanged after the run | Yes | Yes |

Logs: [`logs/submitted.log`](logs/submitted.log) and [`logs/supplement.log`](logs/supplement.log). The full evidence folder, with the audit script's own output, is attached to the run and expires after 90 days.

## Statement and coverage

The question: for n points P on the unit sphere S², let D(P) be the maximum over spherical caps C of | |C ∩ P| − α_C |P| |, where α_C is the normalized area of C. Does the minimum of D(P) over |P| = n tend to infinity?

| Requirement | Lean declaration | Coverage |
| --- | --- | --- |
| The minimum of D(P) tends to infinity | `Jsp000821.tendsto_minCapDiscrepancy_atTop`, `Jsp000821.erdos_988`, `AuditBridge.original_question` | Full |
| n-point sets exist, so the minimum is not vacuous | `Jsp000821.exists_finset_S2_card`, `AuditBridge.exists_card` | Full |
| Open caps, explicit area, indexed points, N^(1/4) bound | the remaining listed theorems | Extra, not required |
| Better constant, \|P\| ≤ 114·D(P)^4 | `Jsp000821.Strengthened.card_le_114_mul_discrepancy_pow_four` | Extra, not required |

`AuditBridge.lean` uses its own definitions of cap, area share and error, and takes the supremum and infimum in the extended reals, so no boundedness condition is hidden in a definition.

## Environment

- GitHub-hosted `ubuntu-24.04` runner, Linux x86_64.
- Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Lake 5.0.0-src+819816b.
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, from the official build cache.

## Limits

- The Mathlib cache is trusted. Mathlib itself was not rebuilt from source.
- `leanchecker` uses Lean's own kernel and replayed only the project's modules. No external checker was run.
- Whether the Lean statement matches the English problem still needs a human reader.
- This report says nothing about priority, acceptance or an award.
