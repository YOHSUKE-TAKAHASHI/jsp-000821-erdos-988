# JSP-000821 (Erdős Problem #988) — Complete Lean 4 Formalization

Unconditional, zero-`sorry` Lean 4 (`v4.33.1`, Mathlib `v4.33.1`) formalization of **JSP-000821** (Erdős Problem #988):

> **Problem (Erdős, 1964; `JSP-000821`).** As the number of points on the unit sphere $S^2 \subset \mathbb{R}^3$ grows, must the spherical cap discrepancy between point counts and normalized surface-area predictions be unbounded?

## Mathematical Solution & Proof Structure (`Jsp000821.lean`)

Wolfgang M. Schmidt (`[Sc69b]`, *Inventiones Mathematicae* **7** (1969), 55–82, DOI `10.1007/bf01418774`) first proved that the spherical cap discrepancy on $S^2$ is unbounded. József Beck (*Mathematika* **31** (1984), 33–41) established the sharp quantitative $N^{1/4}$ lower bound.

`Jsp000821.lean` provides a self-contained, single-module formalization of the quantitative Schmidt–Beck $N^{1/4}$ lower bound (and hence full qualitative unboundedness across all standard closed-cap, open-cap, formula, and indexed formulations), combining Kenneth B. Stolarsky's invariance principle (*Proc. Amer. Math. Soc.* **41** (1973), 575–582; J. S. Brauchart & J. Dick, *Proc. Amer. Math. Soc.* **141** (2013), 2085–2096, `arXiv:1101.4448`) with odd-truncated binomial polynomial majorants of $\sqrt{1 - u}$ (D. Bilyk & J. S. Brauchart, `arXiv:2502.15984`, 2025):

1. **Section 1 (`Statement`) — Canonical Intrinsic Definitions**:
   - Defines `E3 := EuclideanSpace ℝ (Fin 3)`, `S2 := Metric.sphere (0 : E3) 1`, and `sphereProbMeasure`, Mathlib's canonical cone-derived normalized surface probability measure `((volume : Measure E3).toSphere Set.univ)⁻¹ • (volume : Measure E3).toSphere`.
   - Defines `surfaceAreaFrac`, `closedCap`, `openCap`, `capAreaFormula`, `capDiscrepancyAt`, `openCapDiscrepancyAt`, `capDiscrepancy`, and the extremal $N$-point discrepancy `minCapDiscrepancy`.
2. **Section 2 (`PolynomialBound`) — Odd-Truncated Binomial Majorants of $\sqrt{1 - u}$**:
   - Proves the exact first-order ODE $(1 - u) P_K'(u) + \tfrac{1}{2} P_K(u) = (K + 1) c_{K+1} u^K$, pointwise dominance $\sqrt{1 - u} \le P_{2R-1}(u)$ on $[-1, 1]$ (`sqrt_le_approxSqrtPoly_odd`), two-sided Wallis tail bounds, and at degree $R = 16N$ the discrete-vs-continuous square-root energy deficit (`key_sqrt_deficit_bound`):
     $$\frac{1}{2}\int_{-1}^1 \sqrt{1 - s}\,ds - \frac{1}{N^2}\sum_{j,k=1}^N \sqrt{1 - u_{jk}} \ge \frac{1}{24\,N^{3/2}}.$$
3. **Section 3 (`SphereMeasure`) — Archimedes Hat-Box Theorem & Zonal Integration**:
   - Proves `IsProbabilityMeasure sphereProbMeasure`, full $O(3)$ orthogonal invariance (`measurePreserving_sphereHomeomorph`) via Householder reflections, Archimedes' exact cap-area formula `surfaceAreaFrac (closedCap c t) = surfaceAreaFrac (openCap c t) = (1 - t) / 2` for all $c \in S^2$ and $t \in [-1, 1]$, and `integral_zonal_sphereProbMeasure`.
4. **Section 4 (`Stolarsky`) — Welch Moment-Excess & Stolarsky's Invariance Principle**:
   - Proves `welch_moment_excess` and `stolarsky_invariance_unnormClosed`, deriving the $L^2$ lower bound $\frac{\sqrt{2}}{96}\sqrt{N}$ and pointwise witness lower bounds $\frac{1}{12} N^{1/4}$ for both closed and open spherical caps.
5. **Section 5 (`MainProof`) — Main Erdős #988 / `JSP-000821` Theorems**:
   - Constructs explicit $N$-point subsets on $S^2$ for every $N \in \mathbb{N}$ (`exists_finset_S2_card`).
   - Proves `Jsp000821.erdos_988`, `Jsp000821.erdos_988_openCap`, `Jsp000821.erdos_988_formula`, `Jsp000821.erdos_988_indexed`, `Jsp000821.tendsto_minCapDiscrepancy_atTop`, `Jsp000821.schmidt_beck_minCapDiscrepancy_lower_bound`, and `Jsp000821.jsp_000821`.

## Target Theorems & Axiom Audit (`AxiomCheck.lean` / `AXIOM_AUDIT.txt`)

The seven target theorems contain no `sorry` or `admit` and, in the audit output recorded in `AXIOM_AUDIT.txt` under `leanprover/lean4:v4.33.1`, depend solely on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`:

- `Jsp000821.erdos_988`
- `Jsp000821.erdos_988_openCap`
- `Jsp000821.erdos_988_formula`
- `Jsp000821.erdos_988_indexed`
- `Jsp000821.tendsto_minCapDiscrepancy_atTop`
- `Jsp000821.schmidt_beck_minCapDiscrepancy_lower_bound`
- `Jsp000821.jsp_000821`

## Supplement: A Better Constant (`Strengthened.lean`)

`Strengthened.lean` is a later addition. It is not part of the proof commit submitted to the prize (`4e7849fd978f2005de0f026840699c84372f4d27`). It imports `Jsp000821.lean`, which is unchanged, and uses the same definitions. With $D(P)$ = `capDiscrepancy P`, it proves:

- `Jsp000821.Strengthened.card_le_114_mul_discrepancy_pow_four`: $|P| \le 114\, D(P)^4$ for every nonempty finite $P \subseteq S^2$.
- `Jsp000821.Strengthened.minCapDiscrepancy_lower_bound_114`: $(N/114)^{1/4} \le$ `minCapDiscrepancy N` for every $N \ge 1$.

The factor in front of $N^{1/4}$ rises from $1/12 \approx 0.083$ to $114^{-1/4} \approx 0.306$. The proof applies the moment bounds to the shifted kernel $((1 + \langle x, y \rangle)/2)^m$, keeps the diagonal terms for $m \ge N$, and sums the whole tail exactly.

This improves an explicit constant in a formal proof. The $N^{1/4}$ rate is Beck's (1984), and the supplement does not claim the best constant known in the literature. `StrengthenedAxiomCheck.lean` prints the axioms used.

## Relation to Earlier Lean Work

An earlier complete Lean 4 formalization of this theorem is public in [`plby/lean-proofs`](https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos988.lean) (`Erdos988.erdos_988`, first committed there on 2026-08-17; formal authors listed as Codex and GPT-5.6 Sol). It also follows the Stolarsky / Bilyk–Brauchart route, and its quantitative bound `|P| ≤ 512 · D(P)^4` has a better constant than the `(1/12) · N^(1/4)` in `Jsp000821.lean`. The later supplement `Strengthened.lean` proves `|P| ≤ 114 · D(P)^4`; its shifted kernel and diagonal bound also appear in that earlier file. This repository does not claim to be the first formalization. See `ATTRIBUTION.md`.

## Build & Verification Instructions

```bash
lake exe cache get
lake build
lake env lean AxiomCheck.lean
lake env lean StrengthenedAxiomCheck.lean
```

The build and the check of the seven target theorems run in GitHub Actions (`.github/workflows/build.yml`). A longer self-check of the submitted commit and of the supplement is in `.github/workflows/lean-verify.yml`.
