/-
Copyright 2026 Yohsuke Takahashi.
SPDX-License-Identifier: Apache-2.0

Standalone single-file Lean 4 (v4.33.1 / Mathlib v4.33.1) formalization of
JSP-000821 (Erdős Problem #988):
As the number of points on S² grows, the spherical cap discrepancy between cap
point counts and normalized surface-area predictions is unbounded
(Wolfgang M. Schmidt, Invent. Math. 7 (1969), 55–82; József Beck, Mathematika 31 (1984), 33–41).
-/
import Mathlib

open MeasureTheory Measure Metric Set Filter intervalIntegral
open scoped Real InnerProductSpace Topology ENNReal NNReal Pointwise


/-! ## Module: `Jsp000821/Statement.lean` -/
namespace Jsp000821

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `S² = {x ∈ ℝ³ : ‖x‖ = 1}`. -/
abbrev S2 : Set E3 := Metric.sphere (0 : E3) 1

/-- Mathlib's canonical cone-derived normalized surface probability measure on `S²`,
obtained by normalizing `(volume : Measure E3).toSphere`. -/
noncomputable def sphereProbMeasure : Measure S2 :=
  ((volume : Measure E3).toSphere Set.univ)⁻¹ • (volume : Measure E3).toSphere

/-- The intrinsic normalized surface-area fraction `μ̃(A) ∈ [0, 1]` of a subset `A ⊆ ℝ³` on `S²`,
measured by `sphereProbMeasure`. -/
noncomputable def surfaceAreaFrac (A : Set E3) : ℝ :=
  (sphereProbMeasure ((Subtype.val : S2 → E3) ⁻¹' A)).toReal

/-- Closed spherical cap `C(c, t) = {x ∈ S² : t ≤ ⟪x, c⟫}` with axis `c` and height `t`. -/
def closedCap (c : E3) (t : ℝ) : Set E3 :=
  {x ∈ S2 | t ≤ ⟪x, c⟫_ℝ}

/-- Open spherical cap `C°(c, t) = {x ∈ S² : t < ⟪x, c⟫}` with axis `c` and height `t`. -/
def openCap (c : E3) (t : ℝ) : Set E3 :=
  {x ∈ S2 | t < ⟪x, c⟫_ℝ}

/-- Closed-form Archimedes spherical-cap area fraction `(1 - clamp_{[-1,1]}(t)) / 2`. -/
noncomputable def capAreaFormula (t : ℝ) : ℝ :=
  (1 - max (-1 : ℝ) (min 1 t)) / 2

/-- Unnormalized closed-cap discrepancy `|#(P ∩ C(c, t)) - |P| · μ̃(C(c, t))|`
for a finite point set `P ⊆ S²`. -/
noncomputable def capDiscrepancyAt (P : Finset E3) (c : E3) (t : ℝ) : ℝ :=
  |(((P : Set E3) ∩ closedCap c t).ncard : ℝ) -
    (P.card : ℝ) * surfaceAreaFrac (closedCap c t)|

/-- Unnormalized open-cap discrepancy `|#(P ∩ C°(c, t)) - |P| · μ̃(C°(c, t))|`
for a finite point set `P ⊆ S²`. -/
noncomputable def openCapDiscrepancyAt (P : Finset E3) (c : E3) (t : ℝ) : ℝ :=
  |(((P : Set E3) ∩ openCap c t).ncard : ℝ) -
    (P.card : ℝ) * surfaceAreaFrac (openCap c t)|

/-- Supremum spherical-cap discrepancy `D(P) = sup_{c ∈ S², t ∈ [-1, 1]} |#(P ∩ C(c, t)) - |P| μ̃(C(c, t))|`. -/
noncomputable def capDiscrepancy (P : Finset E3) : ℝ :=
  sSup {d : ℝ | ∃ c ∈ S2, ∃ t ∈ Set.Icc (-1 : ℝ) 1, d = capDiscrepancyAt P c t}

/-- Extremal minimum spherical-cap discrepancy `Δ(N) = inf_{|P| = N, P ⊆ S²} D(P)` over all
`N`-element subsets `P ⊆ S²`. -/
noncomputable def minCapDiscrepancy (N : ℕ) : ℝ :=
  sInf {D : ℝ | ∃ P : Finset E3, (P : Set E3) ⊆ S2 ∧ P.card = N ∧ D = capDiscrepancy P}

end Jsp000821


/-! ## Module: `Jsp000821/PolynomialBound.lean` -/
namespace Jsp000821

/-- Positive binomial series coefficients `c_m = (-1)^{m-1} C(1/2, m)` for
`1 - √(1 - u) = ∑_{m ≥ 1} c_m u^m`:
`c 0 = 0`, `c 1 = 1/2`, and `c (m + 2) = ((2m + 1) / (2m + 4)) * c (m + 1)`. -/
noncomputable def binomHalfCoeff : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | m + 2 => ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 2))) * binomHalfCoeff (m + 1)

@[simp]
lemma binomHalfCoeff_zero : binomHalfCoeff 0 = 0 := rfl

@[simp]
lemma binomHalfCoeff_one : binomHalfCoeff 1 = 1 / 2 := rfl

lemma binomHalfCoeff_succ_succ (m : ℕ) :
    binomHalfCoeff (m + 2) =
      ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 2))) * binomHalfCoeff (m + 1) := rfl

lemma binomHalfCoeff_rec {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) * binomHalfCoeff (k + 1) =
      ((k : ℝ) - 1 / 2) * binomHalfCoeff k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 1 + m + 1 = m + 2 by omega, show 1 + m = m + 1 by omega, binomHalfCoeff_succ_succ]
  have hpos : (2 * ((m : ℝ) + 2)) ≠ 0 := by positivity
  push_cast
  field_simp [hpos]
  ring

lemma binomHalfCoeff_pos : ∀ {m : ℕ}, 1 ≤ m → 0 < binomHalfCoeff m
  | 0, h => by omega
  | 1, _ => by norm_num
  | m + 2, _ => by
      rw [binomHalfCoeff_succ_succ]
      exact mul_pos (by positivity) (binomHalfCoeff_pos (Nat.succ_pos m))

lemma binomHalfCoeff_nonneg (m : ℕ) : 0 ≤ binomHalfCoeff m := by
  cases m with
  | zero => simp
  | succ k => exact (binomHalfCoeff_pos (Nat.succ_pos k)).le

lemma binomHalfCoeff_antitone_succ {k : ℕ} (hk : 1 ≤ k) :
    binomHalfCoeff (k + 1) ≤ binomHalfCoeff k := by
  have hrec := binomHalfCoeff_rec hk
  have hpos : 0 < binomHalfCoeff k := binomHalfCoeff_pos hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hle : ((k : ℝ) + 1) * binomHalfCoeff (k + 1) ≤ ((k : ℝ) + 1) * binomHalfCoeff k := by
    rw [hrec]
    nlinarith
  exact le_of_mul_le_mul_left hle hk1

/-- Residual tail sum `b_K = 1 - ∑_{m=1}^K c_m`. -/
noncomputable def binomTail (K : ℕ) : ℝ :=
  1 - ∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m

lemma binomTail_zero : binomTail 0 = 1 := by
  simp [binomTail]

lemma binomTail_succ (K : ℕ) :
    binomTail (K + 1) = binomTail K - binomHalfCoeff (K + 1) := by
  unfold binomTail
  have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : K + 1 ∉ Finset.Icc 1 K := by simp
  rw [hsplit, Finset.sum_insert hnotmem]
  ring

/-- Exact telescoping closed form: `1 - ∑_{m=1}^K c_m = 2(K + 1) c_{K+1}` for all `K ≥ 0`. -/
theorem binomTail_eq (K : ℕ) :
    binomTail K = 2 * ((K : ℝ) + 1) * binomHalfCoeff (K + 1) := by
  induction K with
  | zero => simp [binomTail_zero]
  | succ k ih =>
      rw [binomTail_succ, ih]
      have hrec := binomHalfCoeff_rec (k := k + 1) (by omega)
      push_cast at hrec ⊢
      linarith

lemma binomTail_pos (K : ℕ) : 0 < binomTail K := by
  rw [binomTail_eq]
  have hc := binomHalfCoeff_pos (m := K + 1) (by omega)
  positivity

lemma binomTail_ratio {K : ℕ} (hK : 1 ≤ K) :
    2 * (K : ℝ) * binomTail K = (2 * (K : ℝ) - 1) * binomTail (K - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  simp only [Nat.add_sub_cancel_left]
  rw [binomTail_eq (1 + m), binomTail_eq m]
  have hrec := binomHalfCoeff_rec (k := m + 1) (by omega)
  rw [show 1 + m = m + 1 by omega]
  push_cast at hrec ⊢
  nlinarith

/-- Elementary Wallis upper bound: `(b_K)^2 * (2K + 1) ≤ 1`, hence `b_K ≤ 1 / √(2K + 1)`. -/
lemma binomTail_sq_mul_le_one (K : ℕ) :
    binomTail K ^ 2 * (2 * (K : ℝ) + 1) ≤ 1 := by
  induction K with
  | zero => simp [binomTail_zero]
  | succ m ih =>
      have hrat := binomTail_ratio (K := m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hrat
      have hsq :
          (2 * ((m : ℝ) + 1)) ^ 2 * (binomTail (m + 1) ^ 2 * (2 * ((m : ℝ) + 1) + 1)) ≤
            (2 * ((m : ℝ) + 1)) ^ 2 * (binomTail m ^ 2 * (2 * (m : ℝ) + 1)) := by
        have h1 : (2 * ((m : ℝ) + 1)) ^ 2 * binomTail (m + 1) ^ 2 =
            (2 * ((m : ℝ) + 1) - 1) ^ 2 * binomTail m ^ 2 := by
          have := congrArg (fun x : ℝ => x ^ 2) hrat
          push_cast at this ⊢
          linarith
        nlinarith [sq_nonneg (binomTail m)]
      have hstep : binomTail (m + 1) ^ 2 * (2 * ((m : ℝ) + 1) + 1) ≤
          binomTail m ^ 2 * (2 * (m : ℝ) + 1) :=
        le_of_mul_le_mul_left hsq (by positivity)
      push_cast
      linarith

lemma binomTail_le_inv_sqrt (K : ℕ) :
    binomTail K ≤ 1 / Real.sqrt (2 * (K : ℝ) + 1) := by
  have hpos : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hpos)]
  have hsq : (binomTail K * Real.sqrt (2 * (K : ℝ) + 1)) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos.le, one_pow]
    exact binomTail_sq_mul_le_one K
  exact le_of_sq_le_sq hsq (by positivity)

/-- Elementary Wallis lower bound: `(1 / 4) ≤ (b_K)^2 * K` for `K ≥ 1`, hence `1 / (2√K) ≤ b_K`. -/
lemma quarter_le_binomTail_sq_mul {K : ℕ} (hK : 1 ≤ K) :
    (1 / 4 : ℝ) ≤ binomTail K ^ 2 * (K : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  clear hK
  induction m with
  | zero =>
      norm_num [binomTail]
  | succ k ih =>
      have hrat := binomTail_ratio (K := 1 + k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hrat
      have h1 : (2 * ((1 + k + 1 : ℕ) : ℝ)) ^ 2 * binomTail (1 + k + 1) ^ 2 =
          (2 * ((1 + k + 1 : ℕ) : ℝ) - 1) ^ 2 * binomTail (1 + k) ^ 2 := by
        have := congrArg (fun x : ℝ => x ^ 2) hrat
        linarith
      have hsq :
          (2 * ((1 + k + 1 : ℕ) : ℝ)) ^ 2 * (binomTail (1 + k) ^ 2 * ((1 + k : ℕ) : ℝ)) ≤
            (2 * ((1 + k + 1 : ℕ) : ℝ)) ^ 2 *
              (binomTail (1 + k + 1) ^ 2 * ((1 + k + 1 : ℕ) : ℝ)) := by
        have hk0 : (0 : ℝ) ≤ binomTail (1 + k) ^ 2 := sq_nonneg _
        push_cast at h1 ⊢
        nlinarith
      have hstep : binomTail (1 + k) ^ 2 * ((1 + k : ℕ) : ℝ) ≤
          binomTail (1 + k + 1) ^ 2 * ((1 + k + 1 : ℕ) : ℝ) :=
        le_of_mul_le_mul_left hsq (by positivity)
      rw [show 1 + (k + 1) = 1 + k + 1 by omega]
      linarith

lemma inv_two_sqrt_le_binomTail {K : ℕ} (hK : 1 ≤ K) :
    1 / (2 * Real.sqrt (K : ℝ)) ≤ binomTail K := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  rw [div_le_iff₀ (by positivity)]
  have hsq : (1 : ℝ) ^ 2 ≤ (binomTail K * (2 * Real.sqrt (K : ℝ))) ^ 2 := by
    have hq := quarter_le_binomTail_sq_mul hK
    have : (binomTail K * (2 * Real.sqrt (K : ℝ))) ^ 2 = 4 * (binomTail K ^ 2 * (K : ℝ)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hKpos.le]
      ring
    linarith
  have hnn : 0 ≤ binomTail K * (2 * Real.sqrt (K : ℝ)) :=
    mul_nonneg (binomTail_pos K).le (by positivity)
  exact (sq_le_sq₀ zero_le_one hnn).mp hsq

/-- Truncated degree-`K` Taylor polynomial `P_K(u) = 1 - ∑_{m=1}^K c_m u^m` for `√(1 - u)`. -/
noncomputable def approxSqrtPoly (K : ℕ) (u : ℝ) : ℝ :=
  1 - ∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m * u ^ m

lemma continuous_approxSqrtPoly (K : ℕ) : Continuous (approxSqrtPoly K) := by
  unfold approxSqrtPoly
  continuity

lemma approxSqrtPoly_zero (K : ℕ) : approxSqrtPoly K 0 = 1 := by
  unfold approxSqrtPoly
  have h0 : ∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m * (0 : ℝ) ^ m = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm1 : m ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    simp [zero_pow hm1]
  linarith

lemma abs_approxSqrtPoly_le_two (K : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |approxSqrtPoly K u| ≤ 2 := by
  have habs_u : |u| ≤ 1 := abs_le.mpr hu
  have hsum : |∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m * u ^ m| ≤ 1 := by
    calc
      |∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m * u ^ m|
          ≤ ∑ m ∈ Finset.Icc 1 K, |binomHalfCoeff m * u ^ m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [abs_mul, abs_of_nonneg (binomHalfCoeff_nonneg m), abs_pow]
          exact mul_le_of_le_one_right (binomHalfCoeff_nonneg m) (pow_le_one₀ (abs_nonneg u) habs_u)
      _ = 1 - binomTail K := by unfold binomTail; ring
      _ ≤ 1 := by linarith [binomTail_pos K]
  unfold approxSqrtPoly
  have htri := abs_sub (1 : ℝ) (∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m * u ^ m)
  rw [abs_one] at htri
  linarith

lemma hasDerivAt_approxSqrtPoly (K : ℕ) (u : ℝ) :
    HasDerivAt (approxSqrtPoly K)
      (-∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m * ((m : ℝ) * u ^ (m - 1))) u := by
  unfold approxSqrtPoly
  have hsum :
      HasDerivAt (fun x : ℝ => ∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m * x ^ m)
        (∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m * ((m : ℝ) * u ^ (m - 1))) u := by
    exact HasDerivAt.fun_sum fun m _ => (hasDerivAt_pow m u).const_mul (binomHalfCoeff m)
  exact hsum.const_sub (1 : ℝ)

/-- Exact first-order differential equation satisfied by `P_K`:
`(1 - u) P_K'(u) + (1/2) P_K(u) = (K + 1) c_{K+1} u^K`. -/
theorem approxSqrtPoly_ode (K : ℕ) (u : ℝ) :
    (1 - u) * (-∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m * ((m : ℝ) * u ^ (m - 1))) +
      (1 / 2 : ℝ) * approxSqrtPoly K u =
      ((K : ℝ) + 1) * binomHalfCoeff (K + 1) * u ^ K := by
  induction K with
  | zero =>
      simp [approxSqrtPoly]
  | succ k ih =>
      have hsplit1 :
          ∑ m ∈ Finset.Icc 1 (k + 1), binomHalfCoeff m * ((m : ℝ) * u ^ (m - 1)) =
            (∑ m ∈ Finset.Icc 1 k, binomHalfCoeff m * ((m : ℝ) * u ^ (m - 1))) +
              binomHalfCoeff (k + 1) * (((k + 1 : ℕ) : ℝ) * u ^ k) := by
        have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        simp [add_comm]
      have hsplit2 :
          approxSqrtPoly (k + 1) u =
            approxSqrtPoly k u - binomHalfCoeff (k + 1) * u ^ (k + 1) := by
        unfold approxSqrtPoly
        have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        ring
      rw [hsplit1, hsplit2]
      have hrec := binomHalfCoeff_rec (k := k + 1) (by omega)
      have hpow : u * u ^ k = u ^ (k + 1) := by rw [pow_succ, mul_comm]
      have lhs_step :
          (1 - u) *
              (-((∑ m ∈ Finset.Icc 1 k, binomHalfCoeff m * ((m : ℝ) * u ^ (m - 1))) +
                binomHalfCoeff (k + 1) * (((k + 1 : ℕ) : ℝ) * u ^ k))) +
            (1 / 2 : ℝ) * (approxSqrtPoly k u - binomHalfCoeff (k + 1) * u ^ (k + 1)) =
          ((1 - u) * (-∑ m ∈ Finset.Icc 1 k, binomHalfCoeff m * ((m : ℝ) * u ^ (m - 1))) +
              (1 / 2 : ℝ) * approxSqrtPoly k u) -
            (((k + 1 : ℕ) : ℝ) * binomHalfCoeff (k + 1)) * u ^ k +
            ((((k + 1 : ℕ) : ℝ) - 1 / 2) * binomHalfCoeff (k + 1)) * (u * u ^ k) := by
        ring
      rw [lhs_step, ih, hpow]
      push_cast at hrec ⊢
      calc
        ((k : ℝ) + 1) * binomHalfCoeff (k + 1) * u ^ k -
            ((k : ℝ) + 1) * binomHalfCoeff (k + 1) * u ^ k +
            ((k : ℝ) + 1 - 1 / 2) * binomHalfCoeff (k + 1) * u ^ (k + 1)
          = (((k : ℝ) + 1 - 1 / 2) * binomHalfCoeff (k + 1)) * u ^ (k + 1) := by ring
        _ = (((k : ℝ) + 1 + 1) * binomHalfCoeff (k + 2)) * u ^ (k + 1) := by rw [← hrec]
        _ = ((k : ℝ) + 1 + 1) * binomHalfCoeff (k + 1 + 1) * u ^ (k + 1) := by ring

/-- Integrating-factor derivative on `(-∞, 1)`:
`d/du [P_K(u) / √(1 - u)] = (K + 1) c_{K+1} u^K / (√(1 - u))^3`. -/
lemma hasDerivAt_approxSqrtPoly_div_sqrt (K : ℕ) {u : ℝ} (hu : u < 1) :
    HasDerivAt (fun x : ℝ => approxSqrtPoly K x / Real.sqrt (1 - x))
      ((((K : ℝ) + 1) * binomHalfCoeff (K + 1) * u ^ K) / (Real.sqrt (1 - u)) ^ 3) u := by
  have h1u : 0 < 1 - u := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1u
  have hdP := hasDerivAt_approxSqrtPoly K u
  have hdS : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x)) (-1 / (2 * Real.sqrt (1 - u))) u := by
    simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).sqrt h1u.ne'
  have hdiv := hdP.div hdS hsqrt_pos.ne'
  refine hdiv.congr_deriv ?_
  have hode := approxSqrtPoly_ode K u
  have hsq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt h1u.le
  set D : ℝ := ∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m * ((m : ℝ) * u ^ (m - 1))
  change (-D * Real.sqrt (1 - u) - approxSqrtPoly K u * (-1 / (2 * Real.sqrt (1 - u)))) /
      Real.sqrt (1 - u) ^ 2 =
    (((K : ℝ) + 1) * binomHalfCoeff (K + 1) * u ^ K) / Real.sqrt (1 - u) ^ 3
  have hode' : (1 - u) * (-D) + (1 / 2 : ℝ) * approxSqrtPoly K u =
      ((K : ℝ) + 1) * binomHalfCoeff (K + 1) * u ^ K := hode
  field_simp [hsqrt_pos.ne']
  rw [hsq]
  linarith

/-- Exact integral representation of `P_K(u) - √(1 - u)` for all `u < 1`. -/
theorem approxSqrtPoly_sub_sqrt_eq_integral (K : ℕ) {u : ℝ} (hu2 : u < 1) :
    approxSqrtPoly K u - Real.sqrt (1 - u) =
      Real.sqrt (1 - u) *
        ∫ s in (0 : ℝ)..u,
          (((K : ℝ) + 1) * binomHalfCoeff (K + 1) * s ^ K) / (Real.sqrt (1 - s)) ^ 3 := by
  have h1u : 0 < 1 - u := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1u
  have huIcc : ∀ s ∈ Set.uIcc (0 : ℝ) u, s < 1 := by
    intro s hs
    rcases Set.mem_uIcc.mp hs with ⟨_, hsu⟩ | ⟨_, hs0⟩ <;> linarith
  have hcont : ContinuousOn
      (fun s : ℝ => (((K : ℝ) + 1) * binomHalfCoeff (K + 1) * s ^ K) / (Real.sqrt (1 - s)) ^ 3)
      (Set.uIcc (0 : ℝ) u) := by
    refine ContinuousOn.div (by fun_prop) ?_ ?_
    · fun_prop
    · intro s hs
      exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by linarith [huIcc s hs])).ne'
  have hint : IntervalIntegrable
      (fun s : ℝ => (((K : ℝ) + 1) * binomHalfCoeff (K + 1) * s ^ K) / (Real.sqrt (1 - s)) ^ 3)
      MeasureTheory.volume 0 u :=
    hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => approxSqrtPoly K x / Real.sqrt (1 - x))
    (f' := fun s : ℝ =>
      (((K : ℝ) + 1) * binomHalfCoeff (K + 1) * s ^ K) / (Real.sqrt (1 - s)) ^ 3)
    (fun x hx => hasDerivAt_approxSqrtPoly_div_sqrt K (huIcc x hx))
    hint
  rw [hftc, approxSqrtPoly_zero]
  simp only [sub_zero, Real.sqrt_one, div_one]
  field_simp [hsqrt_pos.ne']

/-- Pointwise dominance on `[-1, 1]` for every odd degree `K = 2R - 1` (`R ≥ 1`):
`√(1 - u) ≤ P_{2R - 1}(u)` for all `u ∈ [-1, 1]`. -/
theorem sqrt_le_approxSqrtPoly_odd {R : ℕ} (hR : 1 ≤ R) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt (1 - u) ≤ approxSqrtPoly (2 * R - 1) u := by
  have hopen : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, Real.sqrt (1 - x) ≤ approxSqrtPoly (2 * R - 1) x := by
    intro x ⟨_, hx2⟩
    suffices 0 ≤ approxSqrtPoly (2 * R - 1) x - Real.sqrt (1 - x) by linarith
    rw [approxSqrtPoly_sub_sqrt_eq_integral (2 * R - 1) hx2]
    refine mul_nonneg (Real.sqrt_nonneg _) ?_
    obtain ⟨m, hm⟩ : ∃ m, 2 * R - 1 = 2 * m + 1 := ⟨R - 1, by omega⟩
    rw [hm]
    have hcoeff : 0 ≤ (((2 * m + 1 : ℕ) : ℝ) + 1) * binomHalfCoeff (2 * m + 1 + 1) :=
      mul_nonneg (by positivity) (binomHalfCoeff_nonneg _)
    rcases le_total 0 x with hx0 | hx0
    · refine intervalIntegral.integral_nonneg hx0 fun s hs => ?_
      have hs_pow : 0 ≤ s ^ (2 * m + 1) := pow_nonneg hs.1 _
      have hden : 0 ≤ (Real.sqrt (1 - s)) ^ 3 := pow_nonneg (Real.sqrt_nonneg _) 3
      exact div_nonneg (mul_nonneg hcoeff hs_pow) hden
    · rw [intervalIntegral.integral_symm]
      have hint_nonpos :
          ∫ s in x..(0 : ℝ),
            ((((2 * m + 1 : ℕ) : ℝ) + 1) * binomHalfCoeff (2 * m + 1 + 1) * s ^ (2 * m + 1)) /
              (Real.sqrt (1 - s)) ^ 3 ≤ 0 := by
        have hle0 :
            ∫ s in x..(0 : ℝ),
              ((((2 * m + 1 : ℕ) : ℝ) + 1) * binomHalfCoeff (2 * m + 1 + 1) * s ^ (2 * m + 1)) /
                (Real.sqrt (1 - s)) ^ 3 ≤
              ∫ _s in x..(0 : ℝ), (0 : ℝ) := by
          refine intervalIntegral.integral_mono_on hx0 ?_ intervalIntegrable_const fun s hs => ?_
          · refine (ContinuousOn.div (by fun_prop) (by fun_prop) ?_).intervalIntegrable
            intro t ht
            rw [Set.uIcc_of_le hx0] at ht
            have ht1 : t < 1 := by linarith [ht.2]
            exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by linarith)).ne'
          · have hs_nonpos : s ^ (2 * m + 1) ≤ 0 := Odd.pow_nonpos ⟨m, rfl⟩ hs.2
            have hnum :
                (((2 * m + 1 : ℕ) : ℝ) + 1) * binomHalfCoeff (2 * m + 1 + 1) * s ^ (2 * m + 1) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hcoeff hs_nonpos
            have hden : 0 ≤ (Real.sqrt (1 - s)) ^ 3 := pow_nonneg (Real.sqrt_nonneg _) 3
            exact div_nonpos_of_nonpos_of_nonneg hnum hden
        simpa using hle0
      linarith
  have hclosed : IsClosed {x : ℝ | Real.sqrt (1 - x) ≤ approxSqrtPoly (2 * R - 1) x} :=
    isClosed_le (by fun_prop) (continuous_approxSqrtPoly _)
  have hcl : Set.Icc (-1 : ℝ) 1 ⊆ {x : ℝ | Real.sqrt (1 - x) ≤ approxSqrtPoly (2 * R - 1) x} := by
    rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact hclosed.closure_subset_iff.mpr hopen
  exact hcl hu

/-- Quantitative uniform bound away from `u = 1`: on `[-1 + δ, 1 - δ]` (`0 < δ < 1`),
`0 ≤ P_{2R-1}(u) - √(1 - u) ≤ √2 * (1 - δ)^(2R) / δ^(3/2)`. -/
lemma approxSqrtPoly_sub_sqrt_le_on_compact {R : ℕ} (hR : 1 ≤ R) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {u : ℝ} (hu : u ∈ Set.Icc (-1 + δ) (1 - δ)) :
    approxSqrtPoly (2 * R - 1) u - Real.sqrt (1 - u) ≤
      Real.sqrt 2 * (1 - δ) ^ (2 * R) / (Real.sqrt δ) ^ 3 := by
  have hu1 : -1 < u := by linarith [hu.1]
  have hu2 : u < 1 := by linarith [hu.2]
  have habs_u : |u| ≤ 1 - δ := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  rw [approxSqrtPoly_sub_sqrt_eq_integral (2 * R - 1) hu2]
  have hsqrt_le : Real.sqrt (1 - u) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by linarith)
  have h2R : (2 * R - 1) + 1 = 2 * R := by omega
  have hKcast : (((2 * R - 1 : ℕ) : ℝ) + 1) = (2 * (R : ℝ)) := by
    exact_mod_cast h2R
  have hc_le : 2 * (2 * (R : ℝ)) * binomHalfCoeff (2 * R) ≤ 1 := by
    have hbt : binomTail (2 * R - 1) = 2 * (2 * (R : ℝ)) * binomHalfCoeff (2 * R) := by
      rw [binomTail_eq (2 * R - 1), h2R, hKcast]
    rw [← hbt]
    have := binomTail_le_inv_sqrt (2 * R - 1)
    have h1 : (1 : ℝ) ≤ Real.sqrt (2 * ((2 * R - 1 : ℕ) : ℝ) + 1) := by
      have harg : (1 : ℝ) ≤ 2 * ((2 * R - 1 : ℕ) : ℝ) + 1 := by
        have : (0 : ℝ) ≤ 2 * ((2 * R - 1 : ℕ) : ℝ) := by positivity
        linarith
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 * ((2 * R - 1 : ℕ) : ℝ) + 1) := Real.sqrt_le_sqrt harg
    calc
      binomTail (2 * R - 1) ≤ 1 / Real.sqrt (2 * ((2 * R - 1 : ℕ) : ℝ) + 1) := this
      _ ≤ 1 / 1 := div_le_div_of_nonneg_left zero_le_one zero_lt_one h1
      _ = 1 := by norm_num
  have hc_half : (2 * (R : ℝ)) * binomHalfCoeff (2 * R) ≤ 1 := by
    linarith [binomHalfCoeff_nonneg (2 * R)]
  have hden_pos : 0 < (Real.sqrt δ) ^ 3 := pow_pos (Real.sqrt_pos.mpr hδ0) 3
  have hint_bound :
      |∫ s in (0 : ℝ)..u,
        ((((2 * R - 1 : ℕ) : ℝ) + 1) * binomHalfCoeff (2 * R - 1 + 1) * s ^ (2 * R - 1)) /
          (Real.sqrt (1 - s)) ^ 3| ≤
        (1 - δ) ^ (2 * R) / (Real.sqrt δ) ^ 3 := by
    have hbound_s :
        ∀ s ∈ Set.uIoc (0 : ℝ) u,
          ‖((((2 * R - 1 : ℕ) : ℝ) + 1) * binomHalfCoeff (2 * R - 1 + 1) * s ^ (2 * R - 1)) /
            (Real.sqrt (1 - s)) ^ 3‖ ≤
            (1 - δ) ^ (2 * R - 1) / (Real.sqrt δ) ^ 3 := by
      intro s hs_oc
      have hs : s ∈ Set.uIcc (0 : ℝ) u := Set.uIoc_subset_uIcc hs_oc
      have hs_abs : |s| ≤ 1 - δ := by
        rcases Set.mem_uIcc.mp hs with ⟨hs0, hsu⟩ | ⟨hsu, hs0⟩
        · rw [abs_of_nonneg hs0]; linarith [hu.2]
        · rw [abs_of_nonpos hs0]; linarith [hu.1]
      have h1s : δ ≤ 1 - s := by
        have := (abs_le.mp hs_abs).2
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, h2R, hKcast]
      have hnum_nn : 0 ≤ (2 * (R : ℝ)) * binomHalfCoeff (2 * R) :=
        mul_nonneg (by positivity) (binomHalfCoeff_nonneg _)
      rw [abs_of_nonneg hnum_nn, abs_of_pos (pow_pos (Real.sqrt_pos.mpr (by linarith)) 3)]
      have hnum_le :
          ((2 * (R : ℝ)) * binomHalfCoeff (2 * R)) * |s| ^ (2 * R - 1) ≤ (1 - δ) ^ (2 * R - 1) := by
        calc
          ((2 * (R : ℝ)) * binomHalfCoeff (2 * R)) * |s| ^ (2 * R - 1)
              ≤ 1 * (1 - δ) ^ (2 * R - 1) :=
                mul_le_mul hc_half (pow_le_pow_left₀ (abs_nonneg s) hs_abs _)
                  (pow_nonneg (abs_nonneg s) _) zero_le_one
          _ = (1 - δ) ^ (2 * R - 1) := one_mul _
      have hden_le : (Real.sqrt δ) ^ 3 ≤ (Real.sqrt (1 - s)) ^ 3 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h1s) 3
      exact div_le_div₀ (pow_nonneg (by linarith) _) hnum_le hden_pos hden_le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound_s
    rw [Real.norm_eq_abs, sub_zero] at hnorm
    calc
      |∫ s in (0 : ℝ)..u,
          ((((2 * R - 1 : ℕ) : ℝ) + 1) * binomHalfCoeff (2 * R - 1 + 1) * s ^ (2 * R - 1)) /
            (Real.sqrt (1 - s)) ^ 3|
          ≤ ((1 - δ) ^ (2 * R - 1) / (Real.sqrt δ) ^ 3) * |u| := hnorm
      _ ≤ ((1 - δ) ^ (2 * R - 1) / (Real.sqrt δ) ^ 3) * (1 - δ) :=
          mul_le_mul_of_nonneg_left habs_u (div_nonneg (pow_nonneg (by linarith) _) hden_pos.le)
      _ = (1 - δ) ^ (2 * R) / (Real.sqrt δ) ^ 3 := by
          rw [div_mul_eq_mul_div, ← pow_succ, h2R]
  have hint_le := (le_abs_self _).trans hint_bound
  calc
    Real.sqrt (1 - u) *
        ∫ s in (0 : ℝ)..u,
          ((((2 * R - 1 : ℕ) : ℝ) + 1) * binomHalfCoeff (2 * R - 1 + 1) * s ^ (2 * R - 1)) /
            (Real.sqrt (1 - s)) ^ 3
        ≤ Real.sqrt 2 * ((1 - δ) ^ (2 * R) / (Real.sqrt δ) ^ 3) := by
          have hint_nn :
              0 ≤ ∫ s in (0 : ℝ)..u,
                ((((2 * R - 1 : ℕ) : ℝ) + 1) * binomHalfCoeff (2 * R - 1 + 1) * s ^ (2 * R - 1)) /
                  (Real.sqrt (1 - s)) ^ 3 := by
            have hdiff := sqrt_le_approxSqrtPoly_odd hR ⟨hu1.le, hu2.le⟩
            have heq := approxSqrtPoly_sub_sqrt_eq_integral (2 * R - 1) hu2
            have hpos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (by linarith)
            nlinarith
          exact mul_le_mul hsqrt_le hint_le hint_nn (Real.sqrt_nonneg _)
    _ = Real.sqrt 2 * (1 - δ) ^ (2 * R) / (Real.sqrt δ) ^ 3 := by ring

/-- Zonal `L¹` approximation error on `[-1, 1]`:
`err R = (1/2) ∫_{-1}^1 (P_{2R-1}(u) - √(1 - u)) du`. -/
noncomputable def approxSqrtErr (R : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, (approxSqrtPoly (2 * R - 1) u - Real.sqrt (1 - u))

lemma integral_pow_symm (m : ℕ) :
    (1 / 2 : ℝ) * (∫ u in (-1 : ℝ)..1, u ^ m) =
      if Even m then 1 / ((m : ℝ) + 1) else 0 := by
  rw [integral_pow]
  split_ifs with hev
  · obtain ⟨r, rfl⟩ := hev
    have hodd : Odd (r + r + 1) := ⟨r, by ring⟩
    rw [hodd.neg_one_pow, one_pow]
    push_cast
    ring
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
    obtain ⟨r, rfl⟩ := hodd
    have hev' : Even (2 * r + 1 + 1) := ⟨r + 1, by ring⟩
    rw [hev'.neg_one_pow, one_pow]
    ring

lemma integral_approxSqrtPoly_odd {R : ℕ} (hR : 1 ≤ R) :
    (1 / 2 : ℝ) * (∫ u in (-1 : ℝ)..1, approxSqrtPoly (2 * R - 1) u) =
      1 - ∑ r ∈ Finset.Ico 1 R, binomHalfCoeff (2 * r) / (2 * (r : ℝ) + 1) := by
  unfold approxSqrtPoly
  have hsum_cont : Continuous (fun u : ℝ =>
      ∑ m ∈ Finset.Icc 1 (2 * R - 1), binomHalfCoeff m * u ^ m) := by
    continuity
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hsum_cont.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num only
  rw [intervalIntegral.integral_finsetSum]
  · have hsum_eval :
        (1 / 2 : ℝ) *
            (∑ m ∈ Finset.Icc 1 (2 * R - 1),
              ∫ u in (-1 : ℝ)..1, binomHalfCoeff m * u ^ m) =
          ∑ r ∈ Finset.Ico 1 R, binomHalfCoeff (2 * r) / (2 * (r : ℝ) + 1) := by
      rw [Finset.mul_sum]
      have hstep :
          ∑ m ∈ Finset.Icc 1 (2 * R - 1),
              (1 / 2 : ℝ) * (∫ u in (-1 : ℝ)..1, binomHalfCoeff m * u ^ m) =
            ∑ m ∈ Finset.Icc 1 (2 * R - 1),
              if Even m then binomHalfCoeff m / ((m : ℝ) + 1) else 0 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / 2 : ℝ),
          mul_assoc, integral_pow_symm]
        split_ifs <;> ring
      rw [hstep, ← Finset.sum_filter]
      refine Finset.sum_nbij (fun m => m / 2) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
        rcases hm with ⟨⟨h1, h2⟩, ⟨r, rfl⟩⟩
        omega
      · intro m₁ hm₁ m₂ hm₂ hdiv
        simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
        rcases hm₁.2 with ⟨r₁, rfl⟩
        rcases hm₂.2 with ⟨r₂, rfl⟩
        dsimp at hdiv
        omega
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_Ico] at hr
        refine ⟨2 * r, ?_, by dsimp; omega⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, ⟨r, by omega⟩⟩
      · intro m hm
        simp only [Finset.mem_filter] at hm
        rcases hm.2 with ⟨r, rfl⟩
        have hdiv : (r + r) / 2 = r := by omega
        rw [hdiv, show r + r = 2 * r by omega]
        push_cast
        rfl
    linarith
  · intro m _
    exact (continuous_const.mul (continuous_pow m)).intervalIntegrable _ _

lemma approxSqrtErr_step {R : ℕ} (hR : 1 ≤ R) :
    approxSqrtErr R - approxSqrtErr (R + 1) =
      binomHalfCoeff (2 * R) / (2 * (R : ℝ) + 1) := by
  unfold approxSqrtErr
  have hintP (K : ℕ) : IntervalIntegrable (approxSqrtPoly K) MeasureTheory.volume (-1) 1 :=
    (continuous_approxSqrtPoly K).intervalIntegrable _ _
  have hintS : IntervalIntegrable (fun u : ℝ => Real.sqrt (1 - u)) MeasureTheory.volume (-1) 1 :=
    (by fun_prop : Continuous fun u : ℝ => Real.sqrt (1 - u)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hintP _) hintS,
    intervalIntegral.integral_sub (hintP _) hintS]
  have h1 := integral_approxSqrtPoly_odd hR
  have h2 := integral_approxSqrtPoly_odd (R := R + 1) (by omega)
  have hIco : Finset.Ico 1 (R + 1) = insert R (Finset.Ico 1 R) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp)] at h2
  linarith

lemma tendsto_approxSqrtErr_zero : Tendsto approxSqrtErr atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 4) (ε / 8)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hpow_zero :
      Tendsto (fun R : ℕ => Real.sqrt 2 * (1 - δ) ^ (2 * R) / (Real.sqrt δ) ^ 3) atTop (𝓝 0) := by
    have hp : Tendsto (fun R : ℕ => ((1 - δ) ^ 2) ^ R) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith)
    have hmul := (hp.const_mul (Real.sqrt 2)).div_const ((Real.sqrt δ) ^ 3)
    simpa [pow_mul] using hmul
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hpow_zero) (ε / 4) (by positivity)
  refine ⟨max 1 N₀, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left 1 N₀).trans hR
  have hRN₀ : N₀ ≤ R := (le_max_right 1 N₀).trans hR
  have hmid_small : Real.sqrt 2 * (1 - δ) ^ (2 * R) / (Real.sqrt δ) ^ 3 < ε / 4 := by
    have := hN₀ R hRN₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  have herr_nn : 0 ≤ approxSqrtErr R := by
    unfold approxSqrtErr
    refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun u hu => ?_)
    linarith [sqrt_le_approxSqrtPoly_odd hR1 hu]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn]
  let g : ℝ → ℝ := fun u => approxSqrtPoly (2 * R - 1) u - Real.sqrt (1 - u)
  have hg_cont : Continuous g := (continuous_approxSqrtPoly _).sub (by fun_prop)
  have hg_le_four : ∀ u ∈ Set.Icc (-1 : ℝ) 1, g u ≤ 4 := by
    intro u hu
    have hP := (le_abs_self _).trans (abs_approxSqrtPoly_le_two (2 * R - 1) hu)
    have hS : 0 ≤ Real.sqrt (1 - u) := Real.sqrt_nonneg _
    dsimp [g]
    linarith
  have hsplitA := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (a := -1) (b := -1 + δ) (c := 1)
    (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
  have hsplitB := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (a := -1 + δ) (b := 1 - δ) (c := 1)
    (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
  have hI1 : ∫ u in (-1 : ℝ)..(-1 + δ), g u ≤ 4 * δ := by
    have hmono : ∫ u in (-1 : ℝ)..(-1 + δ), g u ≤ ∫ _u in (-1 : ℝ)..(-1 + δ), (4 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
        intervalIntegrable_const fun u hu => hg_le_four u ⟨hu.1, by linarith [hu.2]⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hI3 : ∫ u in (1 - δ)..1, g u ≤ 4 * δ := by
    have hmono : ∫ u in (1 - δ)..1, g u ≤ ∫ _u in (1 - δ)..1, (4 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
        intervalIntegrable_const fun u hu => hg_le_four u ⟨by linarith [hu.1], hu.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hI2 :
      ∫ u in (-1 + δ)..(1 - δ), g u ≤
        2 * (Real.sqrt 2 * (1 - δ) ^ (2 * R) / (Real.sqrt δ) ^ 3) := by
    set C := Real.sqrt 2 * (1 - δ) ^ (2 * R) / (Real.sqrt δ) ^ 3
    have hC0 : 0 ≤ C := by positivity
    have hmono : ∫ u in (-1 + δ)..(1 - δ), g u ≤ ∫ _u in (-1 + δ)..(1 - δ), C := by
      refine intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
        intervalIntegrable_const fun u hu => approxSqrtPoly_sub_sqrt_le_on_compact hR1 hδ0 hδ1 hu
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : (1 - δ) - (-1 + δ) ≤ 2 := by linarith
    exact hmono.trans (mul_le_mul_of_nonneg_right hlen hC0)
  have hδ_le : δ ≤ ε / 8 := min_le_right _ _
  have htot : ∫ u in (-1 : ℝ)..1, g u < 2 * ε := by
    have : ∫ u in (-1 : ℝ)..1, g u =
        (∫ u in (-1 : ℝ)..(-1 + δ), g u) +
          (∫ u in (-1 + δ)..(1 - δ), g u) +
          (∫ u in (1 - δ)..1, g u) := by
      linarith [hsplitA, hsplitB]
    linarith
  change (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, g u < ε
  linarith

/-- Quantitative upper bound on the `L¹` approximation error:
`err R ≤ b_{2R - 1} / (2R + 1)` for every `R ≥ 1`. -/
theorem approxSqrtErr_le {R : ℕ} (hR : 1 ≤ R) :
    approxSqrtErr R ≤ binomTail (2 * R - 1) / (2 * (R : ℝ) + 1) := by
  have htel : ∀ k : ℕ,
      approxSqrtErr R - approxSqrtErr (R + k) ≤
        (binomTail (2 * R - 1) - binomTail (2 * (R + k) - 1)) / (2 * (R : ℝ) + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
        have hstep := approxSqrtErr_step (R := R + m) (by omega)
        have hbt :
            binomTail (2 * (R + m) - 1) - binomTail (2 * (R + m + 1) - 1) =
              binomHalfCoeff (2 * (R + m)) + binomHalfCoeff (2 * (R + m) + 1) := by
          have h1 := binomTail_succ (2 * (R + m) - 1)
          have h2 := binomTail_succ (2 * (R + m))
          rw [show 2 * (R + m) - 1 + 1 = 2 * (R + m) by omega] at h1
          rw [show 2 * (R + m + 1) - 1 = 2 * (R + m) + 1 by omega]
          linarith
        have hterm :
            binomHalfCoeff (2 * (R + m)) / (2 * ((R + m : ℕ) : ℝ) + 1) ≤
              (binomHalfCoeff (2 * (R + m)) + binomHalfCoeff (2 * (R + m) + 1)) /
                (2 * (R : ℝ) + 1) := by
          have hnum : binomHalfCoeff (2 * (R + m)) ≤
              binomHalfCoeff (2 * (R + m)) + binomHalfCoeff (2 * (R + m) + 1) := by
            linarith [binomHalfCoeff_nonneg (2 * (R + m) + 1)]
          have hden : (2 * (R : ℝ) + 1) ≤ (2 * ((R + m : ℕ) : ℝ) + 1) := by
            push_cast; linarith
          exact div_le_div₀
            (add_nonneg (binomHalfCoeff_nonneg _) (binomHalfCoeff_nonneg _))
            hnum (by positivity) hden
        calc
          approxSqrtErr R - approxSqrtErr (R + (m + 1))
              = (approxSqrtErr R - approxSqrtErr (R + m)) +
                  (approxSqrtErr (R + m) - approxSqrtErr (R + m + 1)) := by
                    rw [show R + (m + 1) = R + m + 1 by omega]; ring
          _ ≤ (binomTail (2 * R - 1) - binomTail (2 * (R + m) - 1)) / (2 * (R : ℝ) + 1) +
                (binomHalfCoeff (2 * (R + m)) + binomHalfCoeff (2 * (R + m) + 1)) /
                  (2 * (R : ℝ) + 1) := by
                rw [hstep]; exact add_le_add ih hterm
          _ = (binomTail (2 * R - 1) - binomTail (2 * (R + (m + 1)) - 1)) / (2 * (R : ℝ) + 1) := by
                rw [show R + (m + 1) = R + m + 1 by omega, ← hbt]; ring
  have hbound : ∀ k : ℕ,
      approxSqrtErr R - approxSqrtErr (R + k) ≤ binomTail (2 * R - 1) / (2 * (R : ℝ) + 1) := by
    intro k
    refine (htel k).trans ?_
    have hpos : 0 < binomTail (2 * (R + k) - 1) := binomTail_pos _
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have htend : Tendsto (fun k : ℕ => approxSqrtErr R - approxSqrtErr (R + k)) atTop
      (𝓝 (approxSqrtErr R)) := by
    have hshift : Tendsto (fun k : ℕ => approxSqrtErr (R + k)) atTop (𝓝 0) := by
      have hc := tendsto_approxSqrtErr_zero.comp (tendsto_add_atTop_nat R)
      simpa only [Function.comp_def, add_comm R] using hc
    simpa using tendsto_const_nhds.sub hshift
  exact le_of_tendsto' htend hbound

lemma even_coeff_sum_lower_bound {M R : ℕ} (hM : 1 ≤ M) (hMR : M ≤ R) :
    (1 / 2 : ℝ) * (binomTail (2 * M - 1) - binomTail (2 * R - 1)) ≤
      ∑ r ∈ Finset.Ico M R, binomHalfCoeff (2 * r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMR
  clear hMR
  induction d with
  | zero => simp
  | succ k ih =>
      have hIco : Finset.Ico M (M + k + 1) = insert (M + k) (Finset.Ico M (M + k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [show M + (k + 1) = M + k + 1 by omega, hIco, Finset.sum_insert (by simp)]
      have hbt :
          binomTail (2 * (M + k) - 1) - binomTail (2 * (M + k + 1) - 1) =
            binomHalfCoeff (2 * (M + k)) + binomHalfCoeff (2 * (M + k) + 1) := by
        have h1 := binomTail_succ (2 * (M + k) - 1)
        have h2 := binomTail_succ (2 * (M + k))
        rw [show 2 * (M + k) - 1 + 1 = 2 * (M + k) by omega] at h1
        rw [show 2 * (M + k + 1) - 1 = 2 * (M + k) + 1 by omega]
        linarith
      have hanti := binomHalfCoeff_antitone_succ (k := 2 * (M + k)) (by omega)
      linarith

/-- Master discrete-vs-continuous square-root energy deficit theorem:
if `u : Fin N → Fin N → ℝ` takes values in `[-1, 1]` with `u j j = 1` and satisfies the
nonnegative moment-excess condition `(1/N²) ∑_{j,k} u_{jk}^m ≥ (even m ? 1/(m+1) : 0)`,
then `(1/2) ∫_{-1}^1 √(1 - s) ds - (1/N²) ∑_{j,k} √(1 - u_{jk}) ≥ 1 / (24 * N^(3/2))`
for every `N ≥ 1`. -/
theorem key_sqrt_deficit_bound {N : ℕ} (hN : 1 ≤ N) (u : Fin N → Fin N → ℝ)
    (hu_mem : ∀ j k, u j k ∈ Set.Icc (-1 : ℝ) 1)
    (hu_diag : ∀ j, u j j = 1)
    (hu_mom : ∀ m : ℕ, 1 ≤ m →
      (if Even m then 1 / ((m : ℝ) + 1) else 0) ≤
        (1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, (u j k) ^ m) :
    (1 / (24 * (N : ℝ) * Real.sqrt (N : ℝ))) ≤
      ((1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s)) -
        (1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, Real.sqrt (1 - u j k) := by
  set R : ℕ := 16 * N
  have hR1 : 1 ≤ R := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpt_avg :
      (1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, Real.sqrt (1 - u j k) ≤
        (1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, approxSqrtPoly (2 * R - 1) (u j k) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
      sqrt_le_approxSqrtPoly_odd hR1 (hu_mem j k)
  have hpoly_avg :
      (1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, approxSqrtPoly (2 * R - 1) (u j k) =
        1 - ∑ m ∈ Finset.Icc 1 (2 * R - 1),
          binomHalfCoeff m * ((1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, (u j k) ^ m) := by
    unfold approxSqrtPoly
    have h1 :
        ∑ j : Fin N, ∑ k : Fin N,
            (1 - ∑ m ∈ Finset.Icc 1 (2 * R - 1), binomHalfCoeff m * (u j k) ^ m) =
          (N : ℝ) ^ 2 -
            ∑ m ∈ Finset.Icc 1 (2 * R - 1),
              binomHalfCoeff m * ∑ j : Fin N, ∑ k : Fin N, (u j k) ^ m := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      congr 1
      · ring
      · rw [Finset.sum_comm]
        trans ∑ y : Fin N, ∑ m ∈ Finset.Icc 1 (2 * R - 1), ∑ x : Fin N,
          binomHalfCoeff m * u x y ^ m
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
    rw [h1, mul_sub]
    have hcancel : (1 / (N : ℝ) ^ 2) * (N : ℝ) ^ 2 = 1 := one_div_mul_cancel (pow_ne_zero 2 hNpos.ne')
    rw [hcancel, Finset.mul_sum]
    refine congrArg (1 - ·) (Finset.sum_congr rfl fun m _ => ?_)
    ring
  have hint_eq :
      (1 / 2 : ℝ) * (∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s)) =
        (1 - ∑ r ∈ Finset.Ico 1 R, binomHalfCoeff (2 * r) / (2 * (r : ℝ) + 1)) -
          approxSqrtErr R := by
    unfold approxSqrtErr
    have hintP : IntervalIntegrable (approxSqrtPoly (2 * R - 1)) MeasureTheory.volume (-1) 1 :=
      (continuous_approxSqrtPoly _).intervalIntegrable _ _
    have hintS : IntervalIntegrable (fun s : ℝ => Real.sqrt (1 - s)) MeasureTheory.volume (-1) 1 :=
      (by fun_prop : Continuous fun s : ℝ => Real.sqrt (1 - s)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hintP hintS]
    linarith [integral_approxSqrtPoly_odd hR1]
  have hsum_excess :
      ∑ r ∈ Finset.Ico N R,
          binomHalfCoeff (2 * r) *
            (((1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, (u j k) ^ (2 * r)) -
              1 / (2 * (r : ℝ) + 1)) ≤
        (∑ m ∈ Finset.Icc 1 (2 * R - 1),
          binomHalfCoeff m * ((1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, (u j k) ^ m)) -
          ∑ r ∈ Finset.Ico 1 R, binomHalfCoeff (2 * r) / (2 * (r : ℝ) + 1) := by
    have hint_rewrite :
        ∑ r ∈ Finset.Ico 1 R, binomHalfCoeff (2 * r) / (2 * (r : ℝ) + 1) =
          ∑ m ∈ Finset.Icc 1 (2 * R - 1),
            binomHalfCoeff m * (if Even m then 1 / ((m : ℝ) + 1) else 0) := by
      have hfilt :
          ∑ m ∈ Finset.Icc 1 (2 * R - 1),
              binomHalfCoeff m * (if Even m then 1 / ((m : ℝ) + 1) else 0) =
            ∑ m ∈ (Finset.Icc 1 (2 * R - 1)).filter Even,
              binomHalfCoeff m / ((m : ℝ) + 1) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> ring
      rw [hfilt]
      refine Finset.sum_nbij (fun r => 2 * r) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨r, by omega⟩⟩
      · intro r₁ _ r₂ _ h
        dsimp at h
        omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
        rcases hm with ⟨⟨h1, h2⟩, ⟨r, rfl⟩⟩
        refine ⟨r, ?_, by dsimp; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Ico]
        omega
      · intro r _
        push_cast
        rfl
    rw [hint_rewrite, ← Finset.sum_sub_distrib]
    have hmap_sub :
        (Finset.Ico N R).image (fun r => 2 * r) ⊆ Finset.Icc 1 (2 * R - 1) := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨r, hr, rfl⟩ := hm
      have hr' := Finset.mem_Ico.mp hr
      rw [Finset.mem_Icc]
      omega
    have hinj : Set.InjOn (fun r : ℕ => 2 * r) (Finset.Ico N R : Set ℕ) := by
      intro r₁ _ r₂ _ h
      dsimp at h
      omega
    calc
      ∑ r ∈ Finset.Ico N R,
          binomHalfCoeff (2 * r) *
            (((1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, (u j k) ^ (2 * r)) -
              1 / (2 * (r : ℝ) + 1))
          = ∑ m ∈ (Finset.Ico N R).image (fun r => 2 * r),
              (binomHalfCoeff m * ((1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, (u j k) ^ m) -
                binomHalfCoeff m * (if Even m then 1 / ((m : ℝ) + 1) else 0)) := by
              rw [Finset.sum_image hinj]
              refine Finset.sum_congr rfl fun r _ => ?_
              have hev : Even (2 * r) := ⟨r, by ring⟩
              simp only [hev, ↓reduceIte]
              push_cast; ring
      _ ≤ ∑ m ∈ Finset.Icc 1 (2 * R - 1),
            (binomHalfCoeff m * ((1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, (u j k) ^ m) -
              binomHalfCoeff m * (if Even m then 1 / ((m : ℝ) + 1) else 0)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun m hm _ => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmom := hu_mom m hm1
          nlinarith [binomHalfCoeff_nonneg m]
  have hdiag_even : ∀ r ∈ Finset.Ico N R,
      (1 / (2 * (N : ℝ))) ≤
        ((1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, (u j k) ^ (2 * r)) -
          1 / (2 * (r : ℝ) + 1) := by
    intro r hr
    have hrN : N ≤ r := (Finset.mem_Ico.mp hr).1
    have hsum_ge_N : (N : ℝ) ≤ ∑ j : Fin N, ∑ k : Fin N, (u j k) ^ (2 * r) := by
      calc
        (N : ℝ) = ∑ j : Fin N, (1 : ℝ) := by simp
        _ ≤ ∑ j : Fin N, ∑ k : Fin N, (u j k) ^ (2 * r) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 : (1 : ℝ) = (u j j) ^ (2 * r) := by rw [hu_diag j, one_pow]
            rw [h1]
            exact Finset.single_le_sum (f := fun k : Fin N => (u j k) ^ (2 * r))
              (fun k _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg (u j k)) r)
              (Finset.mem_univ j)
    have h1 : 1 / (N : ℝ) ≤ (1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, (u j k) ^ (2 * r) := by
      calc
        1 / (N : ℝ) = (1 / (N : ℝ) ^ 2) * (N : ℝ) := by field_simp [hNpos.ne']
        _ ≤ (1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, (u j k) ^ (2 * r) :=
            mul_le_mul_of_nonneg_left hsum_ge_N (by positivity)
    have h2 : 1 / (2 * (r : ℝ) + 1) ≤ 1 / (2 * (N : ℝ)) := by
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have : (N : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrN
      linarith
    have hhalf : 1 / (N : ℝ) - 1 / (2 * (N : ℝ)) = 1 / (2 * (N : ℝ)) := by
      field_simp [hNpos.ne']
      ring
    linarith
  have hgain :
      (1 / (4 * (N : ℝ))) * (binomTail (2 * N - 1) - binomTail (2 * R - 1)) ≤
        ∑ r ∈ Finset.Ico N R,
          binomHalfCoeff (2 * r) *
            (((1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, (u j k) ^ (2 * r)) -
              1 / (2 * (r : ℝ) + 1)) := by
    calc
      (1 / (4 * (N : ℝ))) * (binomTail (2 * N - 1) - binomTail (2 * R - 1))
          = (1 / (2 * (N : ℝ))) *
              ((1 / 2 : ℝ) * (binomTail (2 * N - 1) - binomTail (2 * R - 1))) := by ring
      _ ≤ (1 / (2 * (N : ℝ))) * ∑ r ∈ Finset.Ico N R, binomHalfCoeff (2 * r) :=
          mul_le_mul_of_nonneg_left
            (even_coeff_sum_lower_bound hN (by omega)) (by positivity)
      _ = ∑ r ∈ Finset.Ico N R, binomHalfCoeff (2 * r) * (1 / (2 * (N : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ∑ r ∈ Finset.Ico N R,
            binomHalfCoeff (2 * r) *
              (((1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, (u j k) ^ (2 * r)) -
                1 / (2 * (r : ℝ) + 1)) :=
          Finset.sum_le_sum fun r hr =>
            mul_le_mul_of_nonneg_left (hdiag_even r hr) (binomHalfCoeff_nonneg _)
  have hbt_low : 1 / (2 * Real.sqrt (2 * (N : ℝ))) ≤ binomTail (2 * N - 1) := by
    refine le_trans ?_ (inv_two_sqrt_le_binomTail (K := 2 * N - 1) (by omega))
    refine div_le_div_of_nonneg_left zero_le_one
      (mul_pos two_pos (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < 2 * N - 1 by omega)))) ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
    exact_mod_cast (show 2 * N - 1 ≤ 2 * N by omega)
  have hbt_high : binomTail (2 * R - 1) ≤ 1 / (7 * Real.sqrt (N : ℝ)) := by
    refine (binomTail_le_inv_sqrt (2 * R - 1)).trans ?_
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have h49 : (7 * Real.sqrt (N : ℝ)) ^ 2 ≤ (Real.sqrt (2 * ((2 * R - 1 : ℕ) : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hNpos.le, Real.sq_sqrt (by positivity)]
      have hR_val : ((2 * R - 1 : ℕ) : ℝ) = 32 * (N : ℝ) - 1 := by
        have : (2 * R - 1 : ℕ) + 1 = 32 * N := by omega
        have hc : ((2 * R - 1 : ℕ) : ℝ) + 1 = 32 * (N : ℝ) := by exact_mod_cast this
        linarith
      rw [hR_val]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp h49
  have hsqrt2_le : 2 * Real.sqrt (2 * (N : ℝ)) ≤ 3 * Real.sqrt (N : ℝ) := by
    have hsq : (2 * Real.sqrt (2 * (N : ℝ))) ^ 2 ≤ (3 * Real.sqrt (N : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hNpos.le]
      nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hbt_low' : 1 / (3 * Real.sqrt (N : ℝ)) ≤ binomTail (2 * N - 1) := by
    refine le_trans ?_ hbt_low
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hsqrt2_le
  have herr_ub : approxSqrtErr R ≤ 1 / (224 * (N : ℝ) * Real.sqrt (N : ℝ)) := by
    refine (approxSqrtErr_le hR1).trans ?_
    calc
      binomTail (2 * R - 1) / (2 * (R : ℝ) + 1)
          ≤ (1 / (7 * Real.sqrt (N : ℝ))) / (32 * (N : ℝ)) := by
            refine div_le_div₀ (by positivity) hbt_high (by positivity) ?_
            have hRcast : (R : ℝ) = 16 * (N : ℝ) := by exact_mod_cast (rfl : R = 16 * N)
            linarith
      _ = 1 / (224 * (N : ℝ) * Real.sqrt (N : ℝ)) := by field_simp [hNpos.ne']; ring
  have hSpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hnet_num :
      1 / (24 * (N : ℝ) * Real.sqrt (N : ℝ)) ≤
        (1 / (4 * (N : ℝ))) * (1 / (3 * Real.sqrt (N : ℝ)) - 1 / (7 * Real.sqrt (N : ℝ))) -
          1 / (224 * (N : ℝ) * Real.sqrt (N : ℝ)) := by
    have hcalc :
        (1 / (4 * (N : ℝ))) * (1 / (3 * Real.sqrt (N : ℝ)) - 1 / (7 * Real.sqrt (N : ℝ))) -
            1 / (224 * (N : ℝ) * Real.sqrt (N : ℝ)) -
          1 / (24 * (N : ℝ) * Real.sqrt (N : ℝ)) =
        (1 : ℝ) / (672 * (N : ℝ) * Real.sqrt (N : ℝ)) := by
      field_simp [hNpos.ne', hSpos.ne']
      ring
    have hpos_diff : 0 ≤ (1 : ℝ) / (672 * (N : ℝ) * Real.sqrt (N : ℝ)) := by positivity
    linarith
  have hdiff_bt :
      (1 / (4 * (N : ℝ))) * (1 / (3 * Real.sqrt (N : ℝ)) - 1 / (7 * Real.sqrt (N : ℝ))) ≤
        (1 / (4 * (N : ℝ))) * (binomTail (2 * N - 1) - binomTail (2 * R - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end Jsp000821


/-! ## Module: `Jsp000821/SphereMeasure.lean` -/
namespace Jsp000821

/-- Two-dimensional Euclidean space `ℝ²` used for horizontal slices of `ℝ³`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The north pole `e₂ = (0, 0, 1) ∈ ℝ³`. -/
noncomputable def northPole : E3 := EuclideanSpace.single 2 (1 : ℝ)

@[simp]
lemma norm_northPole : ‖northPole‖ = 1 := by
  simp [northPole]

lemma inner_northPole (x : E3) : ⟪x, northPole⟫_ℝ = x 2 := by
  simp [northPole, EuclideanSpace.inner_single_right]

lemma continuous_coord2_E3 : Continuous (fun y : E3 => y 2) :=
  PiLp.continuous_apply 2 _ 2

lemma continuous_coord2_S2 : Continuous (fun x : S2 => (x : E3) 2) :=
  continuous_coord2_E3.comp continuous_subtype_val

lemma toSphere_univ_ne_zero : (volume : Measure E3).toSphere Set.univ ≠ 0 := by
  rw [Measure.toSphere_apply_univ]
  simp [EuclideanSpace.volume_ball_fin_three, Real.pi_pos]

lemma toSphere_univ_ne_top : (volume : Measure E3).toSphere Set.univ ≠ ⊤ :=
  measure_ne_top _ _

instance instIsProbabilityMeasureSphereProbMeasure :
    IsProbabilityMeasure sphereProbMeasure := by
  constructor
  unfold sphereProbMeasure
  rw [Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel toSphere_univ_ne_zero toSphere_univ_ne_top]

/-- Restriction of an orthogonal transformation `U : E3 ≃ₗᵢ[ℝ] E3` to a `Homeomorph S2 S2`. -/
noncomputable def sphereHomeomorph (U : E3 ≃ₗᵢ[ℝ] E3) : S2 ≃ₜ S2 where
  toFun x := ⟨U x.1, by simp [S2, norm_eq_of_mem_sphere x]⟩
  invFun x := ⟨U.symm x.1, by simp [S2, norm_eq_of_mem_sphere x]⟩
  left_inv x := Subtype.ext (U.symm_apply_apply x.1)
  right_inv x := Subtype.ext (U.apply_symm_apply x.1)
  continuous_toFun := (U.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (U.symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma image_Ioo_smul_sphereHomeomorph_preimage (U : E3 ≃ₗᵢ[ℝ] E3) (s : Set S2) :
    Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' (sphereHomeomorph U ⁻¹' s)) =
      U ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' s)) := by
  ext y
  constructor
  · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨r, hr, U x.1, ⟨sphereHomeomorph U x, hx, rfl⟩, ?_⟩
    simp [map_smul]
  · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, hy⟩
    have hy' : y = r • U.symm z.1 := by
      apply U.injective
      rw [map_smul, U.apply_symm_apply]
      exact hy.symm
    subst hy'
    refine ⟨r, hr, U.symm z.1, ⟨(sphereHomeomorph U).symm z, ?_, rfl⟩, rfl⟩
    simpa [sphereHomeomorph] using hz

lemma measurableSet_Ioo_smul_sphere {s : Set S2} (hs : MeasurableSet s) :
    MeasurableSet (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' s)) := by
  have heq :
      Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' s) =
        (Metric.ball (0 : E3) 1 \ {(0 : E3)}) ∩
          (fun y : E3 => ‖y‖⁻¹ • y) ⁻¹' ((Subtype.val : S2 → E3) '' s) := by
    ext y
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨x, hx, rfl⟩, rfl⟩
      have hnorm : ‖r • x.1‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere x, mul_one]
      have hne : r • x.1 ≠ 0 := by
        intro h0
        have : ‖r • x.1‖ = 0 := by simp [h0]
        linarith
      refine ⟨⟨?_, hne⟩, ?_⟩
      · simp [Metric.mem_ball, dist_zero_right, hnorm, hr1]
      · change ‖r • x.1‖⁻¹ • (r • x.1) ∈ (Subtype.val : S2 → E3) '' s
        rw [hnorm, inv_smul_smul₀ hr0.ne']
        exact ⟨x, hx, rfl⟩
    · rintro ⟨⟨hy_ball, hy_ne⟩, hy_proj⟩
      rw [Set.mem_singleton_iff] at hy_ne
      have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
      exact ⟨‖y‖, ⟨hy0, hy1⟩, ‖y‖⁻¹ • y, hy_proj, smul_inv_smul₀ hy0.ne' y⟩
  rw [heq]
  have hm_ann : MeasurableSet (Metric.ball (0 : E3) 1 \ {(0 : E3)}) :=
    (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
  have emb : MeasurableEmbedding (Subtype.val : S2 → E3) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have hm_img : MeasurableSet ((Subtype.val : S2 → E3) '' s) :=
    emb.measurableSet_image.mpr hs
  have hm_proj : Measurable (fun y : E3 => ‖y‖⁻¹ • y) :=
    (measurable_norm.inv).smul measurable_id
  exact hm_ann.inter (hm_proj hm_img)

/-- `sphereProbMeasure` is invariant under every orthogonal transformation of `ℝ³`. -/
theorem measurePreserving_sphereHomeomorph (U : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (sphereHomeomorph U) sphereProbMeasure sphereProbMeasure := by
  refine ⟨(sphereHomeomorph U).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereHomeomorph U).continuous.measurable hs]
  unfold sphereProbMeasure
  rw [Measure.smul_apply, Measure.smul_apply]
  congr 1
  have hs' : MeasurableSet (sphereHomeomorph U ⁻¹' s) :=
    (sphereHomeomorph U).continuous.measurable hs
  rw [Measure.toSphere_apply' volume hs', Measure.toSphere_apply' volume hs,
    image_Ioo_smul_sphereHomeomorph_preimage,
    U.measurePreserving.measure_preimage (measurableSet_Ioo_smul_sphere hs).nullMeasurableSet]

/-- Explicit Householder orthogonal reflection sending an arbitrary unit vector `c ∈ S²`
to `northPole = (0, 0, 1)`. -/
noncomputable def householderToNorthPole (c : E3) (_hc : ‖c‖ = 1) : E3 ≃ₗᵢ[ℝ] E3 := by
  classical
  exact if hce : c = northPole then
    LinearIsometryEquiv.refl ℝ E3
  else
    let w : E3 := c - northPole
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hce
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let f : E3 →ₗ[ℝ] E3 :=
      { toFun := fun x => x - ((2 * ⟪w, x⟫_ℝ) / ‖w‖ ^ 2) • w
        map_add' := fun x y => by
          simp only [inner_add_right, mul_add, add_div, add_smul]
          abel
        map_smul' := fun r x => by
          simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
          congr 2
          ring }
    have hf_idem : ∀ x, f (f x) = x := by
      intro x
      dsimp [f]
      have hww : ⟪w, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
      simp only [inner_sub_right, inner_smul_right, hww]
      have hcoef : (2 * (⟪w, x⟫_ℝ - 2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2 * ‖w‖ ^ 2)) / ‖w‖ ^ 2 =
          -(2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) := by
        field_simp [hw_pos.ne']
        ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hf_norm : ∀ x, ‖f x‖ = ‖x‖ := by
      intro x
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        dsimp [f]
        rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right, real_inner_comm x w]
        field_simp [hw_pos.ne']
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    { toLinearEquiv := LinearEquiv.ofInvolutive f hf_idem
      norm_map' := hf_norm }

lemma householderToNorthPole_apply_self (c : E3) (hc : ‖c‖ = 1) :
    householderToNorthPole c hc c = northPole := by
  unfold householderToNorthPole
  split_ifs with hce
  · exact hce
  · set w : E3 := c - northPole
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hce
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    change c - ((2 * ⟪w, c⟫_ℝ) / ‖w‖ ^ 2) • w = northPole
    have hw_sq : ‖w‖ ^ 2 = 2 * ⟪w, c⟫_ℝ := by
      dsimp [w]
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hc, norm_northPole,
        real_inner_comm northPole c]
      ring
    have hdiv : (2 * ⟪w, c⟫_ℝ) / ‖w‖ ^ 2 = 1 := by
      rw [← hw_sq, div_self hw_pos.ne']
    rw [hdiv, one_smul]
    dsimp [w]
    abel

/-- Orthogonal splitting `ℝ³ ≃ₗᵢ[ℝ] WithLp 2 (ℝ² × ℝ)` into horizontal and vertical coordinates. -/
noncomputable def splitE3Iso : E3 ≃ₗᵢ[ℝ] WithLp 2 (E2 × ℝ) :=
  { toFun := fun p =>
      WithLp.toLp 2 ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i : Fin 2 => p i.castSucc), p 2)
    invFun := fun q =>
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (fun j : Fin 3 =>
          if h : j.1 < 2 then (WithLp.ofLp q).1 ⟨j.1, h⟩ else (WithLp.ofLp q).2)
    map_add' := fun p₁ p₂ => by
      apply (WithLp.equiv 2 (E2 × ℝ)).injective
      ext i
      · fin_cases i <;> rfl
      · rfl
    map_smul' := fun r p => by
      apply (WithLp.equiv 2 (E2 × ℝ)).injective
      ext i
      · fin_cases i <;> rfl
      · rfl
    left_inv := fun p => by
      ext j
      fin_cases j <;> rfl
    right_inv := fun q => by
      apply (WithLp.equiv 2 (E2 × ℝ)).injective
      ext i
      · fin_cases i <;> rfl
      · rfl
    norm_map' := fun p => by
      have hsq :
          ‖WithLp.toLp 2
              ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i : Fin 2 => p i.castSucc), p 2)‖ ^ 2 =
            ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        rfl
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- Horizontal-vertical projection `(p 0, p 1)` and `p 2` preserves 3D Lebesgue measure. -/
noncomputable def splitE3Proj (p : E3) : E2 × ℝ :=
  (WithLp.ofLp (splitE3Iso p))

lemma measurePreserving_splitE3Proj :
    MeasurePreserving splitE3Proj (volume : Measure E3) ((volume : Measure E2).prod volume) :=
  (WithLp.volume_preserving_ofLp (U := E2) (V := ℝ)).comp splitE3Iso.measurePreserving

lemma norm_sq_eq_splitE3Proj (p : E3) :
    ‖p‖ ^ 2 = ‖(splitE3Proj p).1‖ ^ 2 + (splitE3Proj p).2 ^ 2 := by
  rw [← splitE3Iso.norm_map p, WithLp.prod_norm_sq_eq_of_L2]
  simp [splitE3Proj]

lemma norm_sq_E3_coords (p : E3) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

/-- Open polar cone description for `t > 0` around the north pole. -/
lemma cone_northPole_open_eq {t : ℝ} (_ht0 : 0 < t) :
    Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' {x : S2 | t < (x : E3) 2}) =
      {y : E3 | ‖y‖ < 1 ∧ t * ‖y‖ < y 2} := by
  ext y
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨x, hx, rfl⟩, rfl⟩
    have hnorm : ‖r • x.1‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere x, mul_one]
    refine ⟨by linarith, ?_⟩
    rw [hnorm]
    change t * r < r * x.1 2
    nlinarith [ (show t < x.1 2 from hx) ]
  · rintro ⟨hy1, hty⟩
    have hy0 : 0 < ‖y‖ := by
      by_contra hle
      have h0 : ‖y‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg y)
      rw [norm_eq_zero] at h0
      subst h0
      simp at hty
    refine ⟨‖y‖, ⟨hy0, hy1⟩, ‖y‖⁻¹ • y, ?_, smul_inv_smul₀ hy0.ne' y⟩
    have hx_mem : ‖y‖⁻¹ • y ∈ S2 := by
      simp [S2, norm_smul, inv_mul_cancel₀ hy0.ne']
    refine ⟨⟨‖y‖⁻¹ • y, hx_mem⟩, ?_, rfl⟩
    change t < ‖y‖⁻¹ * y 2
    rwa [lt_inv_mul_iff₀ hy0, mul_comm]

lemma cone_northPole_closed_eq {t : ℝ} (ht0 : 0 < t) :
    Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' {x : S2 | t ≤ (x : E3) 2}) =
      {y : E3 | 0 < y 2 ∧ ‖y‖ < 1 ∧ t * ‖y‖ ≤ y 2} := by
  ext y
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨x, hx, rfl⟩, rfl⟩
    have hnorm : ‖r • x.1‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere x, mul_one]
    have hx2 : t ≤ x.1 2 := hx
    refine ⟨?_, by linarith, ?_⟩
    · change 0 < r * x.1 2
      nlinarith
    · rw [hnorm]
      change t * r ≤ r * x.1 2
      nlinarith
  · rintro ⟨hy2_pos, hy1, hty⟩
    have hy0 : 0 < ‖y‖ := by
      by_contra hle
      have h0 : ‖y‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg y)
      rw [norm_eq_zero] at h0
      subst h0
      simp at hy2_pos
    refine ⟨‖y‖, ⟨hy0, hy1⟩, ‖y‖⁻¹ • y, ?_, smul_inv_smul₀ hy0.ne' y⟩
    have hx_mem : ‖y‖⁻¹ • y ∈ S2 := by
      simp [S2, norm_smul, inv_mul_cancel₀ hy0.ne']
    refine ⟨⟨‖y‖⁻¹ • y, hx_mem⟩, ?_, rfl⟩
    change t ≤ ‖y‖⁻¹ * y 2
    rwa [le_inv_mul_iff₀ hy0, mul_comm]

lemma slice_integral_archimedes {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∫⁻ z in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal
          (Real.pi * (min (Real.sqrt (1 - z ^ 2)) (z * Real.sqrt (1 - t ^ 2) / t)) ^ 2) =
      ENNReal.ofReal (Real.pi * (2 * (1 - t) / 3)) := by
  let f : ℝ → ℝ := fun z =>
    if z < t then Real.pi * (z ^ 2 * (1 - t ^ 2) / t ^ 2) else Real.pi * (1 - z ^ 2)
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hf_eq : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      Real.pi * (min (Real.sqrt (1 - z ^ 2)) (z * Real.sqrt (1 - t ^ 2) / t)) ^ 2 = f z := by
    intro z ⟨hz0, hz1⟩
    have h1z : 0 ≤ 1 - z ^ 2 := by nlinarith
    dsimp [f]
    split_ifs with hzt
    · have hcmp : z * Real.sqrt (1 - t ^ 2) / t ≤ Real.sqrt (1 - z ^ 2) := by
        have hsq : (z * Real.sqrt (1 - t ^ 2) / t) ^ 2 ≤ (Real.sqrt (1 - z ^ 2)) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt h1t, Real.sq_sqrt h1z, div_le_iff₀ (sq_pos_of_pos ht0)]
          nlinarith
        exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq
      rw [min_eq_right hcmp, div_pow, mul_pow, Real.sq_sqrt h1t]
    · have htz : t ≤ z := not_lt.mp hzt
      have hcmp : Real.sqrt (1 - z ^ 2) ≤ z * Real.sqrt (1 - t ^ 2) / t := by
        have hsq : (Real.sqrt (1 - z ^ 2)) ^ 2 ≤ (z * Real.sqrt (1 - t ^ 2) / t) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt h1t, Real.sq_sqrt h1z, le_div_iff₀ (sq_pos_of_pos ht0)]
          nlinarith
        exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq
      rw [min_eq_left hcmp, Real.sq_sqrt h1z]
  have hcongr :
      ∫⁻ z in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal
            (Real.pi * (min (Real.sqrt (1 - z ^ 2)) (z * Real.sqrt (1 - t ^ 2) / t)) ^ 2) =
        ∫⁻ z in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f z) :=
    setLIntegral_congr_fun measurableSet_Ioo fun z hz => by rw [hf_eq z hz]
  rw [hcongr]
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)
  have hf_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f z := by
    intro z ⟨hz0, hz1⟩
    dsimp [f]
    split_ifs
    · exact mul_nonneg Real.pi_pos.le (div_nonneg (mul_nonneg (sq_nonneg z) h1t) (sq_nonneg t))
    · exact mul_nonneg Real.pi_pos.le (by nlinarith)
  have hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume := by
    refine IntegrableOn.mono_set ?_ Set.Ioo_subset_Icc_self
    refine Integrable.of_mem_Icc 0 (Real.pi * 1) hf_meas.aemeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    refine ⟨hf_nn z hz, ?_⟩
    dsimp [f]
    split_ifs with hzt
    · refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      rw [div_le_one (sq_pos_of_pos ht0)]
      nlinarith [hz.1]
    · refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      nlinarith [hz.1, hz.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int]
  · congr 1
    rw [Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have h_int1 : IntervalIntegrable f volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le]
      exact hf_int.mono_set fun z hz => ⟨hz.1, hz.2.trans ht1⟩
    have h_int2 : IntervalIntegrable f volume t 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht1.le]
      exact hf_int.mono_set fun z hz => ⟨ht0.trans hz.1, hz.2⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2]
    have hae_ne_t : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ t :=
      ae_iff.mpr (by simp)
    have heval1' : ∫ z in (0 : ℝ)..t, f z =
        ∫ z in (0 : ℝ)..t, (Real.pi * ((1 - t ^ 2) / t ^ 2)) * z ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_ne_t] with z hne hmem
      rw [Set.uIoc_of_le ht0.le] at hmem
      have hzt : z < t := lt_of_le_of_ne hmem.2 hne
      dsimp [f]
      rw [if_pos hzt]
      ring
    have heval2' : ∫ z in t..(1 : ℝ), f z =
        ∫ z in t..(1 : ℝ), Real.pi * (1 - z ^ 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_ne_t] with z _ hmem
      rw [Set.uIoc_of_le ht1.le] at hmem
      have htz : ¬ z < t := not_lt.mpr hmem.1.le
      dsimp [f]
      rw [if_neg htz]
    rw [heval1', heval2', intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const ((continuous_pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, integral_pow]
    field_simp [ht0.ne']
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact hf_nn z ⟨hz.1.le, hz.2.le⟩

lemma volume_cone_northPole_open {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    volume (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' {x : S2 | t < (x : E3) 2})) =
      ENNReal.ofReal (Real.pi * (2 * (1 - t) / 3)) := by
  rw [cone_northPole_open_eq ht0]
  set S_E3 : Set E3 := {y : E3 | ‖y‖ < 1 ∧ t * ‖y‖ < y 2}
  let S_prod : Set (E2 × ℝ) :=
    {q : E2 × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      q.1 ∈ Metric.ball (0 : E2) (min (Real.sqrt (1 - q.2 ^ 2)) (q.2 * Real.sqrt (1 - t ^ 2) / t))}
  have hS_pre : S_E3 = splitE3Proj ⁻¹' S_prod := by
    ext y
    set v := (splitE3Proj y).1
    set z := (splitE3Proj y).2
    have hz_eq : y 2 = z := rfl
    have hnsq : ‖y‖ ^ 2 = ‖v‖ ^ 2 + z ^ 2 := norm_sq_eq_splitE3Proj y
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    simp only [S_E3, S_prod, Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
      lt_min_iff, hz_eq]
    constructor
    · rintro ⟨hy1, hty⟩
      have hz0 : 0 < z := lt_of_le_of_lt (mul_nonneg ht0.le (norm_nonneg y)) hty
      have hz1 : z < 1 := by
        have : z ^ 2 ≤ ‖y‖ ^ 2 := by linarith [sq_nonneg ‖v‖]
        have hlt1 : z ^ 2 < 1 ^ 2 := lt_of_le_of_lt this (by nlinarith [norm_nonneg y])
        nlinarith
      refine ⟨⟨hz0, hz1⟩, ?_, ?_⟩
      · have hv_sq : ‖v‖ ^ 2 < 1 - z ^ 2 := by nlinarith [norm_nonneg y]
        exact (Real.lt_sqrt (norm_nonneg v)).mpr hv_sq
      · have ht_sq : t ^ 2 * (‖v‖ ^ 2 + z ^ 2) < z ^ 2 := by
          rw [← hnsq]
          nlinarith [mul_nonneg ht0.le (norm_nonneg y)]
        have hv_sq : ‖v‖ ^ 2 < (z * Real.sqrt (1 - t ^ 2) / t) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt h1t.le, lt_div_iff₀ (sq_pos_of_pos ht0)]
          linarith
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hv_sq
    · rintro ⟨⟨hz0, hz1⟩, hv1, hv2⟩
      have h1z : 0 ≤ 1 - z ^ 2 := by nlinarith
      have hv1_sq : ‖v‖ ^ 2 < 1 - z ^ 2 := by
        have := (sq_lt_sq₀ (norm_nonneg v) (Real.sqrt_nonneg _)).mpr hv1
        rwa [Real.sq_sqrt h1z] at this
      have hy_lt1 : ‖y‖ < 1 := by
        have : ‖y‖ ^ 2 < 1 ^ 2 := by linarith
        exact lt_of_pow_lt_pow_left₀ 2 zero_le_one this
      have hv2_sq : ‖v‖ ^ 2 < (z * Real.sqrt (1 - t ^ 2) / t) ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg v) (by positivity)).mpr hv2
      rw [div_pow, mul_pow, Real.sq_sqrt h1t.le, lt_div_iff₀ (sq_pos_of_pos ht0)] at hv2_sq
      have hty_sq : (t * ‖y‖) ^ 2 < z ^ 2 := by
        rw [mul_pow, hnsq]
        linarith
      exact ⟨hy_lt1, lt_of_pow_lt_pow_left₀ 2 hz0.le hty_sq⟩
  have hS_prod_meas : MeasurableSet S_prod := by
    have hm1 : MeasurableSet {q : E2 × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1} :=
      measurable_snd measurableSet_Ioo
    have hm2 : IsOpen {q : E2 × ℝ |
        ‖q.1‖ < min (Real.sqrt (1 - q.2 ^ 2)) (q.2 * Real.sqrt (1 - t ^ 2) / t)} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    convert hm1.inter hm2.measurableSet using 1
    ext q; simp [S_prod, Metric.mem_ball, dist_zero_right]
  rw [hS_pre, measurePreserving_splitE3Proj.measure_preimage hS_prod_meas.nullMeasurableSet,
    Measure.prod_apply_symm hS_prod_meas]
  have hslice :
      (∫⁻ z : ℝ, volume ((fun v : E2 => (v, z)) ⁻¹' S_prod) ∂volume) =
        ∫⁻ z in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal
            (Real.pi * (min (Real.sqrt (1 - z ^ 2)) (z * Real.sqrt (1 - t ^ 2) / t)) ^ 2) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hz]
      have hpre :
          (fun v : E2 => (v, z)) ⁻¹' S_prod =
            Metric.ball (0 : E2) (min (Real.sqrt (1 - z ^ 2)) (z * Real.sqrt (1 - t ^ 2) / t)) := by
        ext v
        change (z ∈ Set.Ioo (0 : ℝ) 1 ∧ _) ↔ _
        simp [hz]
      rw [hpre, EuclideanSpace.volume_ball_fin_two]
      have hr_nn : 0 ≤ min (Real.sqrt (1 - z ^ 2)) (z * Real.sqrt (1 - t ^ 2) / t) :=
        le_min (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg hz.1.le (Real.sqrt_nonneg _)) ht0.le)
      rw [← ENNReal.ofReal_pow hr_nn, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    · rw [Set.indicator_of_notMem hz]
      have hpre : (fun v : E2 => (v, z)) ⁻¹' S_prod = ∅ := by
        ext v
        change (z ∈ Set.Ioo (0 : ℝ) 1 ∧ _) ↔ False
        simp [hz]
      simp [hpre]
  rw [hslice, slice_integral_archimedes ht0 ht1]

lemma volume_cone_northPole_closed {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    volume (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' {x : S2 | t ≤ (x : E3) 2})) =
      ENNReal.ofReal (Real.pi * (2 * (1 - t) / 3)) := by
  have hsub :
      Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' {x : S2 | t < (x : E3) 2}) ⊆
        Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' {x : S2 | t ≤ (x : E3) 2}) := by
    rintro y ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨r, hr, x.1, ⟨x, le_of_lt (show t < x.1 2 from hx), rfl⟩, rfl⟩
  apply le_antisymm
  · rw [cone_northPole_closed_eq ht0]
    set S_E3 : Set E3 := {y : E3 | 0 < y 2 ∧ ‖y‖ < 1 ∧ t * ‖y‖ ≤ y 2}
    let S_prod : Set (E2 × ℝ) :=
      {q : E2 × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
        q.1 ∈ Metric.closedBall (0 : E2)
          (min (Real.sqrt (1 - q.2 ^ 2)) (q.2 * Real.sqrt (1 - t ^ 2) / t))}
    have hS_sub : S_E3 ⊆ splitE3Proj ⁻¹' S_prod := by
      intro y ⟨hy2, hy1, hty⟩
      set v := (splitE3Proj y).1
      set z := (splitE3Proj y).2
      have hz_eq : y 2 = z := rfl
      have hz0 : 0 < z := hy2
      have hty_z : t * ‖y‖ ≤ z := hty
      have hnsq : ‖y‖ ^ 2 = ‖v‖ ^ 2 + z ^ 2 := norm_sq_eq_splitE3Proj y
      have h1t : 0 < 1 - t ^ 2 := by nlinarith
      have hz1 : z < 1 := by
        have : z ^ 2 ≤ ‖y‖ ^ 2 := by linarith [sq_nonneg ‖v‖]
        have hlt1 : z ^ 2 < 1 ^ 2 := lt_of_le_of_lt this (by nlinarith [norm_nonneg y])
        nlinarith
      have h1z : 0 ≤ 1 - z ^ 2 := by nlinarith
      refine ⟨⟨hz0, hz1⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, le_min_iff]
      refine ⟨?_, ?_⟩
      · have hv_sq : ‖v‖ ^ 2 ≤ 1 - z ^ 2 := by nlinarith [norm_nonneg y]
        exact (Real.le_sqrt (norm_nonneg v) h1z).mpr hv_sq
      · have ht_sq : t ^ 2 * (‖v‖ ^ 2 + z ^ 2) ≤ z ^ 2 := by
          rw [← hnsq]
          nlinarith [mul_nonneg ht0.le (norm_nonneg y), hty_z]
        have hv_sq : ‖v‖ ^ 2 ≤ (z * Real.sqrt (1 - t ^ 2) / t) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt h1t.le, le_div_iff₀ (sq_pos_of_pos ht0)]
          linarith
        exact (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp hv_sq
    have hS_prod_meas : MeasurableSet S_prod := by
      have hm1 : MeasurableSet {q : E2 × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1} :=
        measurable_snd measurableSet_Ioo
      have hm2 : IsClosed {q : E2 × ℝ |
          ‖q.1‖ ≤ min (Real.sqrt (1 - q.2 ^ 2)) (q.2 * Real.sqrt (1 - t ^ 2) / t)} :=
        isClosed_le (by fun_prop) (by fun_prop)
      convert hm1.inter hm2.measurableSet using 1
      ext q; simp [S_prod, Metric.mem_closedBall, dist_zero_right]
    refine (measure_mono hS_sub).trans ?_
    rw [measurePreserving_splitE3Proj.measure_preimage hS_prod_meas.nullMeasurableSet,
      Measure.prod_apply_symm hS_prod_meas]
    have hslice :
        (∫⁻ z : ℝ, volume ((fun v : E2 => (v, z)) ⁻¹' S_prod) ∂volume) =
          ∫⁻ z in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal
              (Real.pi * (min (Real.sqrt (1 - z ^ 2)) (z * Real.sqrt (1 - t ^ 2) / t)) ^ 2) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hz]
        have hpre :
            (fun v : E2 => (v, z)) ⁻¹' S_prod =
              Metric.closedBall (0 : E2)
                (min (Real.sqrt (1 - z ^ 2)) (z * Real.sqrt (1 - t ^ 2) / t)) := by
          ext v
          change (z ∈ Set.Ioo (0 : ℝ) 1 ∧ _) ↔ _
          simp [hz]
        rw [hpre, EuclideanSpace.volume_closedBall_fin_two]
        have hr_nn : 0 ≤ min (Real.sqrt (1 - z ^ 2)) (z * Real.sqrt (1 - t ^ 2) / t) :=
          le_min (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg hz.1.le (Real.sqrt_nonneg _)) ht0.le)
        rw [← ENNReal.ofReal_pow hr_nn, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
      · rw [Set.indicator_of_notMem hz]
        have hpre : (fun v : E2 => (v, z)) ⁻¹' S_prod = ∅ := by
          ext v
          change (z ∈ Set.Ioo (0 : ℝ) 1 ∧ _) ↔ False
          simp [hz]
        simp [hpre]
    rw [hslice, slice_integral_archimedes ht0 ht1]
  · rw [← volume_cone_northPole_open ht0 ht1]
    exact measure_mono hsub

lemma sphereProbMeasure_northPole_open_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    sphereProbMeasure {x : S2 | t < (x : E3) 2} = ENNReal.ofReal ((1 - t) / 2) := by
  have hmeas : MeasurableSet {x : S2 | t < (x : E3) 2} :=
    (isOpen_lt continuous_const continuous_coord2_S2).measurableSet
  unfold sphereProbMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.toSphere_apply' volume hmeas,
    Measure.toSphere_apply_univ, volume_cone_northPole_open ht0 ht1,
    EuclideanSpace.volume_ball_fin_three]
  rw [finrank_euclideanSpace_fin]
  simp only [Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul]
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  rw [h3, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

lemma sphereProbMeasure_northPole_closed_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    sphereProbMeasure {x : S2 | t ≤ (x : E3) 2} = ENNReal.ofReal ((1 - t) / 2) := by
  have hmeas : MeasurableSet {x : S2 | t ≤ (x : E3) 2} :=
    (isClosed_le continuous_const continuous_coord2_S2).measurableSet
  unfold sphereProbMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.toSphere_apply' volume hmeas,
    Measure.toSphere_apply_univ, volume_cone_northPole_closed ht0 ht1,
    EuclideanSpace.volume_ball_fin_three]
  rw [finrank_euclideanSpace_fin]
  simp only [Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul]
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  rw [h3, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

lemma sphereProbMeasure_northPole_eq_zero (t : ℝ) (ht : -1 < t) (ht1 : t < 1) :
    sphereProbMeasure {x : S2 | (x : E3) 2 = t} = 0 := by
  rcases lt_trichotomy 0 t with ht0 | rfl | ht0
  · exact hdiff_pos_case t ht0 ht1
  · have hmeas : MeasurableSet {x : S2 | (x : E3) 2 = 0} :=
      (isClosed_eq continuous_coord2_S2 continuous_const).measurableSet
    unfold sphereProbMeasure
    rw [Measure.smul_apply, smul_eq_mul, Measure.toSphere_apply' volume hmeas]
    have hsub :
        Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' {x : S2 | (x : E3) 2 = 0}) ⊆
          splitE3Proj ⁻¹' (Set.univ ×ˢ {(0 : ℝ)}) := by
      rintro y ⟨r, _, _, ⟨x, hx, rfl⟩, rfl⟩
      have hx0 : x.1 2 = 0 := hx
      simp [splitE3Proj, splitE3Iso, hx0]
    have hvol0 : volume (splitE3Proj ⁻¹' (Set.univ ×ˢ {(0 : ℝ)})) = 0 := by
      have hm : MeasurableSet ((Set.univ : Set E2) ×ˢ ({(0 : ℝ)} : Set ℝ)) :=
        MeasurableSet.univ.prod (measurableSet_singleton 0)
      rw [measurePreserving_splitE3Proj.measure_preimage hm.nullMeasurableSet,
        Measure.prod_prod, measure_singleton, mul_zero]
    rw [measure_mono_null hsub hvol0, mul_zero, mul_zero]
  · let negU : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.neg ℝ
    have hpre :
        sphereHomeomorph negU ⁻¹' {x : S2 | (x : E3) 2 = -t} = {x : S2 | (x : E3) 2 = t} := by
      ext x
      change -(x : E3) 2 = -t ↔ (x : E3) 2 = t
      constructor <;> intro h <;> linarith
    have hmp := measurePreserving_sphereHomeomorph negU
    have hm : MeasurableSet {x : S2 | (x : E3) 2 = -t} :=
      (isClosed_eq continuous_coord2_S2 continuous_const).measurableSet
    rw [← hpre, hmp.measure_preimage hm.nullMeasurableSet]
    exact hdiff_pos_case (-t) (by linarith) (by linarith)
where
  hdiff_pos_case (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
      sphereProbMeasure {x : S2 | (x : E3) 2 = s} = 0 := by
    have hdiff :
        {x : S2 | (x : E3) 2 = s} =
          {x : S2 | s ≤ (x : E3) 2} \ {x : S2 | s < (x : E3) 2} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
      exact ⟨fun h => ⟨h.symm.le, h.le⟩, fun ⟨h1, h2⟩ => le_antisymm h2 h1⟩
    have hopen_meas : MeasurableSet {x : S2 | s < (x : E3) 2} :=
      (isOpen_lt continuous_const continuous_coord2_S2).measurableSet
    have hsub_oc : {x : S2 | s < (x : E3) 2} ⊆ {x : S2 | s ≤ (x : E3) 2} :=
      fun _ hx => le_of_lt (show s < _ from hx)
    rw [hdiff, measure_sdiff hsub_oc hopen_meas.nullMeasurableSet (measure_ne_top _ _),
      sphereProbMeasure_northPole_closed_pos hs0 hs1,
      sphereProbMeasure_northPole_open_pos hs0 hs1, tsub_self]

lemma coord_abs_le_one (x : S2) : |(x : E3) 2| ≤ 1 := by
  have hx1 : ‖(x : E3)‖ = 1 := norm_eq_of_mem_sphere x
  calc
    |(x : E3) 2| = ‖(x : E3) 2‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖(x : E3)‖ := PiLp.norm_apply_le (x : E3) 2
    _ = 1 := hx1

lemma eq_northPole_of_coord2_eq_one (x : S2) (hz : (x : E3) 2 = 1) :
    (x : E3) = northPole := by
  have hnsq := norm_sq_E3_coords (x : E3)
  rw [norm_eq_of_mem_sphere x, hz] at hnsq
  have hx0 : (x : E3) 0 = 0 := by nlinarith [sq_nonneg ((x : E3) 0), sq_nonneg ((x : E3) 1)]
  have hx1 : (x : E3) 1 = 0 := by nlinarith [sq_nonneg ((x : E3) 0), sq_nonneg ((x : E3) 1)]
  ext i
  fin_cases i
  · simp [northPole, hx0]
  · simp [northPole, hx1]
  · simp [northPole, hz]

lemma eq_neg_northPole_of_coord2_eq_neg_one (x : S2) (hz : (x : E3) 2 = -1) :
    (x : E3) = -northPole := by
  have hnsq := norm_sq_E3_coords (x : E3)
  rw [norm_eq_of_mem_sphere x, hz] at hnsq
  have hx0 : (x : E3) 0 = 0 := by nlinarith [sq_nonneg ((x : E3) 0), sq_nonneg ((x : E3) 1)]
  have hx1 : (x : E3) 1 = 0 := by nlinarith [sq_nonneg ((x : E3) 0), sq_nonneg ((x : E3) 1)]
  ext i
  fin_cases i
  · simp [northPole, hx0]
  · simp [northPole, hx1]
  · simp [northPole, hz]

lemma sphereProbMeasure_northPole_singleton (s : E3) :
    sphereProbMeasure {x : S2 | (x : E3) = s} = 0 := by
  have hmeas : MeasurableSet {x : S2 | (x : E3) = s} :=
    (isClosed_eq continuous_subtype_val continuous_const).measurableSet
  unfold sphereProbMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.toSphere_apply' volume hmeas]
  have hsub :
      Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' {x : S2 | (x : E3) = s}) ⊆
        (ℝ ∙ s : Submodule ℝ E3) := by
    rintro y ⟨r, _, _, ⟨x, rfl, rfl⟩, rfl⟩
    exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  have hne_top : (ℝ ∙ s : Submodule ℝ E3) ≠ ⊤ := by
    intro htop
    have he0 : (EuclideanSpace.single 0 (1 : ℝ) : E3) ∈ (ℝ ∙ s : Submodule ℝ E3) := by
      rw [htop]; trivial
    have he1 : (EuclideanSpace.single 1 (1 : ℝ) : E3) ∈ (ℝ ∙ s : Submodule ℝ E3) := by
      rw [htop]; trivial
    rw [Submodule.mem_span_singleton] at he0 he1
    rcases he0 with ⟨c0, hc0⟩
    rcases he1 with ⟨c1, hc1⟩
    have h00 : c0 * s 0 = 1 := by simpa using congrArg (fun v : E3 => v 0) hc0
    have h01 : c0 * s 1 = 0 := by simpa using congrArg (fun v : E3 => v 1) hc0
    have h11 : c1 * s 1 = 1 := by simpa using congrArg (fun v : E3 => v 1) hc1
    have hc0_ne : c0 ≠ 0 := fun h => by simp [h] at h00
    have hs1_zero : s 1 = 0 := (mul_eq_zero.mp h01).resolve_left hc0_ne
    simp [hs1_zero] at h11
  have hvol0 : volume ((ℝ ∙ s : Submodule ℝ E3) : Set E3) = 0 :=
    Measure.addHaar_submodule volume _ hne_top
  rw [measure_mono_null hsub hvol0, mul_zero, mul_zero]

lemma sphereProbMeasure_northPole_open_all (t : ℝ) :
    sphereProbMeasure {x : S2 | t < (x : E3) 2} = ENNReal.ofReal (capAreaFormula t) := by
  unfold capAreaFormula
  rcases lt_or_ge t (-1) with ht_lo | ht_lo
  · have huniv : {x : S2 | t < (x : E3) 2} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      linarith [(abs_le.mp (coord_abs_le_one x)).1]
    have hclamp : max (-1 : ℝ) (min 1 t) = -1 := by
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    rw [huniv, measure_univ, hclamp]
    norm_num
  · rcases le_or_gt 1 t with ht_hi | ht_hi
    · have hemp : {x : S2 | t < (x : E3) 2} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        linarith [(abs_le.mp (coord_abs_le_one x)).2]
      have hclamp : max (-1 : ℝ) (min 1 t) = 1 := by
        rw [min_eq_left ht_hi, max_eq_right (by norm_num)]
      rw [hemp, measure_empty, hclamp]
      norm_num
    · have hclamp : max (-1 : ℝ) (min 1 t) = t := by
        rw [min_eq_right ht_hi.le, max_eq_right ht_lo]
      rw [hclamp]
      rcases eq_or_lt_of_le ht_lo with rfl | ht_gt_neg1
      · have hcomp :
            {x : S2 | (-1 : ℝ) < (x : E3) 2} = Set.univ \ {x : S2 | (x : E3) = -northPole} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, true_and]
          constructor
          · intro hlt heq
            rw [heq] at hlt
            simp [northPole] at hlt
          · intro hne
            have hge : (-1 : ℝ) ≤ (x : E3) 2 := (abs_le.mp (coord_abs_le_one x)).1
            exact lt_of_le_of_ne hge fun heq =>
              hne (eq_neg_northPole_of_coord2_eq_neg_one x heq.symm)
        have hm_sing : MeasurableSet {x : S2 | (x : E3) = -northPole} :=
          (isClosed_eq continuous_subtype_val continuous_const).measurableSet
        rw [hcomp, measure_sdiff (Set.subset_univ _) hm_sing.nullMeasurableSet (measure_ne_top _ _),
          measure_univ, sphereProbMeasure_northPole_singleton (-northPole), tsub_zero]
        norm_num
      · rcases lt_trichotomy 0 t with ht0 | rfl | ht0
        · exact sphereProbMeasure_northPole_open_pos ht0 ht_hi
        · let negU : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.neg ℝ
          have hmp := measurePreserving_sphereHomeomorph negU
          have hm_pos : MeasurableSet {x : S2 | (0 : ℝ) < (x : E3) 2} :=
            (isOpen_lt continuous_const continuous_coord2_S2).measurableSet
          have hpre :
              sphereHomeomorph negU ⁻¹' {x : S2 | (0 : ℝ) < (x : E3) 2} =
                {x : S2 | (x : E3) 2 < 0} := by
            ext x
            change (0 : ℝ) < -(x : E3) 2 ↔ (x : E3) 2 < 0
            constructor <;> intro h <;> linarith
          have heq_neg :
              sphereProbMeasure {x : S2 | (x : E3) 2 < 0} =
                sphereProbMeasure {x : S2 | (0 : ℝ) < (x : E3) 2} := by
            rw [← hpre, hmp.measure_preimage hm_pos.nullMeasurableSet]
          have hpart1 :
              Set.univ =
                ({x : S2 | (0 : ℝ) < (x : E3) 2} ∪ {x : S2 | (x : E3) 2 < 0}) ∪
                  {x : S2 | (x : E3) 2 = 0} := by
            ext x
            simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
            rcases lt_trichotomy 0 ((x : E3) 2) with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h.symm
            · exact Or.inl (Or.inr h)
          have hdisj1 : Disjoint {x : S2 | (0 : ℝ) < (x : E3) 2} {x : S2 | (x : E3) 2 < 0} :=
            Set.disjoint_left.mpr fun _ h1 h2 => by
              have h1' : (0 : ℝ) < _ := h1
              have h2' : _ < (0 : ℝ) := h2
              linarith
          have hdisj2 :
              Disjoint ({x : S2 | (0 : ℝ) < (x : E3) 2} ∪ {x : S2 | (x : E3) 2 < 0})
                {x : S2 | (x : E3) 2 = 0} := by
            refine Set.disjoint_left.mpr fun x hx h0 => ?_
            have hx0 : (x : E3) 2 = 0 := h0
            rcases hx with h1 | h2
            · have h1' : (0 : ℝ) < (x : E3) 2 := h1; linarith
            · have h2' : (x : E3) 2 < 0 := h2; linarith
          have hm_neg : MeasurableSet {x : S2 | (x : E3) 2 < 0} :=
            (isOpen_lt continuous_coord2_S2 continuous_const).measurableSet
          have hm_zero : MeasurableSet {x : S2 | (x : E3) 2 = 0} :=
            (isClosed_eq continuous_coord2_S2 continuous_const).measurableSet
          have h1 : (1 : ℝ≥0∞) = 2 * sphereProbMeasure {x : S2 | (0 : ℝ) < (x : E3) 2} := by
            calc
              (1 : ℝ≥0∞) = sphereProbMeasure Set.univ := measure_univ.symm
              _ = sphereProbMeasure
                    (({x : S2 | (0 : ℝ) < (x : E3) 2} ∪ {x : S2 | (x : E3) 2 < 0}) ∪
                      {x : S2 | (x : E3) 2 = 0}) := by rw [← hpart1]
              _ = sphereProbMeasure ({x : S2 | (0 : ℝ) < (x : E3) 2} ∪ {x : S2 | (x : E3) 2 < 0}) +
                    sphereProbMeasure {x : S2 | (x : E3) 2 = 0} :=
                  measure_union hdisj2 hm_zero
              _ = sphereProbMeasure {x : S2 | (0 : ℝ) < (x : E3) 2} +
                    sphereProbMeasure {x : S2 | (x : E3) 2 < 0} + 0 := by
                  rw [measure_union hdisj1 hm_neg,
                    sphereProbMeasure_northPole_eq_zero 0 (by norm_num) (by norm_num)]
              _ = 2 * sphereProbMeasure {x : S2 | (0 : ℝ) < (x : E3) 2} := by
                  rw [add_zero, heq_neg, two_mul]
          have h2 : 2 * sphereProbMeasure {x : S2 | (0 : ℝ) < (x : E3) 2} =
              2 * ENNReal.ofReal ((1 - 0) / 2) := by
            rw [← h1]
            have : ENNReal.ofReal ((1 - 0) / 2) = (2 : ℝ≥0∞)⁻¹ := by
              rw [sub_zero, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]
              norm_num
            rw [this, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
          exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h2
        · let negU : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.neg ℝ
          have hmp := measurePreserving_sphereHomeomorph negU
          have hm_cl : MeasurableSet {x : S2 | -t ≤ (x : E3) 2} :=
            (isClosed_le continuous_const continuous_coord2_S2).measurableSet
          have hpre :
              sphereHomeomorph negU ⁻¹' {x : S2 | -t ≤ (x : E3) 2} =
                {x : S2 | (x : E3) 2 ≤ t} := by
            ext x
            change -t ≤ -(x : E3) 2 ↔ (x : E3) 2 ≤ t
            constructor <;> intro h <;> linarith
          have hcomp :
              {x : S2 | t < (x : E3) 2} = Set.univ \ {x : S2 | (x : E3) 2 ≤ t} := by
            ext x; simp [not_le]
          have hm_le : MeasurableSet {x : S2 | (x : E3) 2 ≤ t} :=
            (isClosed_le continuous_coord2_S2 continuous_const).measurableSet
          rw [hcomp, measure_sdiff (Set.subset_univ _) hm_le.nullMeasurableSet (measure_ne_top _ _),
            measure_univ, ← hpre, hmp.measure_preimage hm_cl.nullMeasurableSet,
            sphereProbMeasure_northPole_closed_pos (by linarith) (by linarith)]
          have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
          rw [h1, ← ENNReal.ofReal_sub _ (by linarith)]
          congr 1; ring

lemma sphereProbMeasure_northPole_closed_all (t : ℝ) :
    sphereProbMeasure {x : S2 | t ≤ (x : E3) 2} = ENNReal.ofReal (capAreaFormula t) := by
  rcases lt_or_ge t (-1) with ht_lo | ht_lo
  · have huniv : {x : S2 | t ≤ (x : E3) 2} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      linarith [(abs_le.mp (coord_abs_le_one x)).1]
    have hclamp : capAreaFormula t = 1 := by
      unfold capAreaFormula
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      norm_num
    rw [huniv, measure_univ, hclamp, ENNReal.ofReal_one]
  · rcases lt_or_ge 1 t with ht_hi | ht_hi
    · have hemp : {x : S2 | t ≤ (x : E3) 2} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        linarith [(abs_le.mp (coord_abs_le_one x)).2]
      have hclamp : capAreaFormula t = 0 := by
        unfold capAreaFormula
        rw [min_eq_left ht_hi.le, max_eq_right (by norm_num)]
        norm_num
      rw [hemp, measure_empty, hclamp, ENNReal.ofReal_zero]
    · rcases eq_or_lt_of_le ht_lo with rfl | ht_gt
      · have huniv : {x : S2 | (-1 : ℝ) ≤ (x : E3) 2} = Set.univ := by
          ext x; simp [(abs_le.mp (coord_abs_le_one x)).1]
        have hclamp : capAreaFormula (-1) = 1 := by
          unfold capAreaFormula; norm_num
        rw [huniv, measure_univ, hclamp, ENNReal.ofReal_one]
      · rcases eq_or_lt_of_le ht_hi with rfl | ht_lt
        · have hsing : {x : S2 | (1 : ℝ) ≤ (x : E3) 2} = {x : S2 | (x : E3) = northPole} := by
            ext x
            simp only [Set.mem_ofPred_eq]
            constructor
            · intro hge
              have hle : (x : E3) 2 ≤ 1 := (abs_le.mp (coord_abs_le_one x)).2
              exact eq_northPole_of_coord2_eq_one x (le_antisymm hle hge)
            · intro heq; rw [heq]; simp [northPole]
          have hclamp : capAreaFormula 1 = 0 := by unfold capAreaFormula; norm_num
          rw [hsing, sphereProbMeasure_northPole_singleton, hclamp, ENNReal.ofReal_zero]
        · have hunion :
              {x : S2 | t ≤ (x : E3) 2} =
                {x : S2 | t < (x : E3) 2} ∪ {x : S2 | (x : E3) 2 = t} := by
            ext x; simp [le_iff_lt_or_eq, eq_comm]
          have hdisj : Disjoint {x : S2 | t < (x : E3) 2} {x : S2 | (x : E3) 2 = t} :=
            Set.disjoint_left.mpr fun x h1 h2 => by
              have h1' : t < (x : E3) 2 := h1
              have h2' : (x : E3) 2 = t := h2
              linarith
          have hm_eq : MeasurableSet {x : S2 | (x : E3) 2 = t} :=
            (isClosed_eq continuous_coord2_S2 continuous_const).measurableSet
          rw [hunion, measure_union hdisj hm_eq,
            sphereProbMeasure_northPole_eq_zero t ht_gt ht_lt, add_zero,
            sphereProbMeasure_northPole_open_all t]

/-- Archimedes' theorem for every unit axis `c ∈ S²`:
both closed and open spherical caps have intrinsic `sphereProbMeasure` equal to
`ENNReal.ofReal (capAreaFormula t)`. -/
theorem sphereProbMeasure_openCap {c : E3} (hc : ‖c‖ = 1) (t : ℝ) :
    sphereProbMeasure {x : S2 | t < ⟪(x : E3), c⟫_ℝ} = ENNReal.ofReal (capAreaFormula t) := by
  let U := householderToNorthPole c hc
  have hUc : U c = northPole := householderToNorthPole_apply_self c hc
  have hpre :
      sphereHomeomorph U ⁻¹' {x : S2 | t < (x : E3) 2} =
        {x : S2 | t < ⟪(x : E3), c⟫_ℝ} := by
    ext x
    change t < (U x.1) 2 ↔ t < ⟪x.1, c⟫_ℝ
    rw [← inner_northPole, ← hUc, U.inner_map_map]
  have hm : MeasurableSet {x : S2 | t < (x : E3) 2} :=
    (isOpen_lt continuous_const continuous_coord2_S2).measurableSet
  rw [← hpre, (measurePreserving_sphereHomeomorph U).measure_preimage hm.nullMeasurableSet,
    sphereProbMeasure_northPole_open_all]

theorem sphereProbMeasure_closedCap {c : E3} (hc : ‖c‖ = 1) (t : ℝ) :
    sphereProbMeasure {x : S2 | t ≤ ⟪(x : E3), c⟫_ℝ} = ENNReal.ofReal (capAreaFormula t) := by
  let U := householderToNorthPole c hc
  have hUc : U c = northPole := householderToNorthPole_apply_self c hc
  have hpre :
      sphereHomeomorph U ⁻¹' {x : S2 | t ≤ (x : E3) 2} =
        {x : S2 | t ≤ ⟪(x : E3), c⟫_ℝ} := by
    ext x
    change t ≤ (U x.1) 2 ↔ t ≤ ⟪x.1, c⟫_ℝ
    rw [← inner_northPole, ← hUc, U.inner_map_map]
  have hm : MeasurableSet {x : S2 | t ≤ (x : E3) 2} :=
    (isClosed_le continuous_const continuous_coord2_S2).measurableSet
  rw [← hpre, (measurePreserving_sphereHomeomorph U).measure_preimage hm.nullMeasurableSet,
    sphereProbMeasure_northPole_closed_all]

lemma capAreaFormula_nonneg (t : ℝ) : 0 ≤ capAreaFormula t := by
  unfold capAreaFormula
  have : max (-1 : ℝ) (min 1 t) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  linarith

lemma capAreaFormula_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    capAreaFormula t = (1 - t) / 2 := by
  unfold capAreaFormula
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Exact evaluation of `surfaceAreaFrac` on closed caps for `c ∈ S²`. -/
theorem surfaceAreaFrac_closedCap {c : E3} (hc : ‖c‖ = 1) (t : ℝ) :
    surfaceAreaFrac (closedCap c t) = capAreaFormula t := by
  unfold surfaceAreaFrac closedCap
  have hpre : (Subtype.val : S2 → E3) ⁻¹' {x ∈ S2 | t ≤ ⟪x, c⟫_ℝ} =
      {x : S2 | t ≤ ⟪(x : E3), c⟫_ℝ} := by
    ext x; simp
  rw [hpre, sphereProbMeasure_closedCap hc t, ENNReal.toReal_ofReal (capAreaFormula_nonneg t)]

/-- Exact evaluation of `surfaceAreaFrac` on open caps for `c ∈ S²`. -/
theorem surfaceAreaFrac_openCap {c : E3} (hc : ‖c‖ = 1) (t : ℝ) :
    surfaceAreaFrac (openCap c t) = capAreaFormula t := by
  unfold surfaceAreaFrac openCap
  have hpre : (Subtype.val : S2 → E3) ⁻¹' {x ∈ S2 | t < ⟪x, c⟫_ℝ} =
      {x : S2 | t < ⟪(x : E3), c⟫_ℝ} := by
    ext x; simp
  rw [hpre, sphereProbMeasure_openCap hc t, ENNReal.toReal_ofReal (capAreaFormula_nonneg t)]

/-- Pushforward of `sphereProbMeasure` under `x ↦ ⟪x, c⟫` (`‖c‖ = 1`) is the uniform
probability distribution `(1/2) • volume.restrict [-1, 1]` on `[-1, 1]`
(Archimedes' hat-box distribution theorem). -/
theorem map_inner_sphereProbMeasure {c : E3} (hc : ‖c‖ = 1) :
    Measure.map (fun x : S2 => ⟪(x : E3), c⟫_ℝ) sphereProbMeasure =
      ENNReal.ofReal (1 / 2 : ℝ) • volume.restrict (Set.Icc (-1 : ℝ) 1) := by
  have hmeas_inner : Measurable (fun x : S2 => ⟪(x : E3), c⟫_ℝ) := by fun_prop
  have : IsFiniteMeasure (Measure.map (fun x : S2 => ⟪(x : E3), c⟫_ℝ) sphereProbMeasure) :=
    isFiniteMeasure_map _ _
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hmeas_inner measurableSet_Iic, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Iic]
  have hcomp :
      (fun x : S2 => ⟪(x : E3), c⟫_ℝ) ⁻¹' Set.Iic t =
        Set.univ \ {x : S2 | t < ⟪(x : E3), c⟫_ℝ} := by
    ext x; simp [not_lt]
  have hm_open : MeasurableSet {x : S2 | t < ⟪(x : E3), c⟫_ℝ} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  rw [hcomp, measure_sdiff (Set.subset_univ _) hm_open.nullMeasurableSet (measure_ne_top _ _),
    measure_univ, sphereProbMeasure_openCap hc t]
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
  rw [h1, ← ENNReal.ofReal_sub _ (capAreaFormula_nonneg t)]
  rcases lt_or_ge t (-1) with ht_lo | ht_lo
  · have hinter : Set.Iic t ∩ Set.Icc (-1 : ℝ) 1 = ∅ := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hst hs1 _; linarith
    have hcf : capAreaFormula t = 1 := by
      unfold capAreaFormula
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]; norm_num
    rw [hinter, measure_empty, mul_zero, hcf, sub_self, ENNReal.ofReal_zero]
  · rcases le_or_gt 1 t with ht_hi | ht_hi
    · have hinter : Set.Iic t ∩ Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 :=
        Set.inter_eq_right.mpr fun s hs => hs.2.trans ht_hi
      have hcf : capAreaFormula t = 0 := by
        unfold capAreaFormula
        rw [min_eq_left ht_hi, max_eq_right (by norm_num)]; norm_num
      rw [hinter, Real.volume_Icc, hcf, sub_zero, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    · have hinter : Set.Iic t ∩ Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) t := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans ht_hi.le⟩⟩
      have hcf : capAreaFormula t = (1 - t) / 2 := capAreaFormula_of_mem_Icc ⟨ht_lo, ht_hi.le⟩
      rw [hinter, Real.volume_Icc, hcf, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring

/-- Master zonal integration formula on `S²`:
for every continuous `φ : ℝ → ℝ` and unit vector `c ∈ S²`,
`∫ x : S2, φ ⟪x, c⟫ ∂sphereProbMeasure = (1/2) ∫ s in (-1)..1, φ s`. -/
theorem integral_zonal_sphereProbMeasure {c : E3} (hc : ‖c‖ = 1) {φ : ℝ → ℝ}
    (hφ : Continuous φ) :
    (∫ x : S2, φ ⟪(x : E3), c⟫_ℝ ∂sphereProbMeasure) =
      (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, φ s := by
  have hm : AEMeasurable (fun x : S2 => ⟪(x : E3), c⟫_ℝ) sphereProbMeasure :=
    (by fun_prop : Measurable (fun x : S2 => ⟪(x : E3), c⟫_ℝ)).aemeasurable
  have hmap := map_inner_sphereProbMeasure hc
  have hint_map : AEStronglyMeasurable φ
      (Measure.map (fun x : S2 => ⟪(x : E3), c⟫_ℝ) sphereProbMeasure) :=
    hφ.aestronglyMeasurable
  rw [← integral_map hm hint_map, hmap, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
    Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

end Jsp000821


/-! ## Module: `Jsp000821/Stolarsky.lean` -/
namespace Jsp000821

/-! ### Part 1: Welch / Zonal Moment-Excess Nonnegativity -/

/-- Tensor-monomial expansion of `⟪a, b⟫_ℝ ^ m` on `E3 = ℝ³` indexed by `Fin k`. -/
lemma exists_inner_pow_expansion (m : ℕ) :
    ∃ (k : ℕ) (M : Fin k → E3 → ℝ),
      (∀ i, Continuous (M i)) ∧
      ∀ a b : E3, ⟪a, b⟫_ℝ ^ m = ∑ i : Fin k, M i a * M i b := by
  induction m with
  | zero =>
      refine ⟨1, fun _ _ => 1, fun _ => continuous_const, ?_⟩
      intro a b
      simp
  | succ d ih =>
      rcases ih with ⟨k, M, hcont, hexp⟩
      let M' : Fin (3 * k) → E3 → ℝ :=
        fun idx a => a (finProdFinEquiv.symm idx).1 * M (finProdFinEquiv.symm idx).2 a
      refine ⟨3 * k, M', ?_, ?_⟩
      · intro idx
        exact (PiLp.continuous_apply 2 _ _).mul (hcont _)
      · intro a b
        have hinner : ⟪a, b⟫_ℝ = ∑ r : Fin 3, a r * b r := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [mul_comm]
        have hreindex :
            ∑ idx : Fin (3 * k), M' idx a * M' idx b =
              ∑ r : Fin 3, ∑ i : Fin k, (a r * M i a) * (b r * M i b) := by
          rw [← finProdFinEquiv.sum_comp]
          dsimp [M']
          simp_rw [finProdFinEquiv.symm_apply_apply]
          rw [Fintype.sum_prod_type]
        rw [pow_succ, hreindex, hexp a b, hinner, Finset.sum_mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
        ring

lemma inner_mem_Icc_of_S2 (x y : S2) :
    ⟪(x : E3), (y : E3)⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
  apply abs_le.mp
  calc
    |⟪(x : E3), (y : E3)⟫_ℝ| ≤ ‖(x : E3)‖ * ‖(y : E3)‖ := abs_real_inner_le_norm _ _
    _ = 1 := by rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one]

lemma inner_self_of_S2 (x : S2) :
    ⟪(x : E3), (x : E3)⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]

lemma norm_sub_eq_sqrt_two_mul_of_S2 (x y : S2) :
    ‖(x : E3) - (y : E3)‖ = Real.sqrt 2 * Real.sqrt (1 - ⟪(x : E3), (y : E3)⟫_ℝ) := by
  have hsq : ‖(x : E3) - (y : E3)‖ ^ 2 = 2 * (1 - ⟪(x : E3), (y : E3)⟫_ℝ) := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]
    ring
  have h1 : 0 ≤ 1 - ⟪(x : E3), (y : E3)⟫_ℝ := by
    linarith [(inner_mem_Icc_of_S2 x y).2]
  calc
    ‖(x : E3) - (y : E3)‖ = Real.sqrt (‖(x : E3) - (y : E3)‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (2 * (1 - ⟪(x : E3), (y : E3)⟫_ℝ)) := by rw [hsq]
    _ = Real.sqrt 2 * Real.sqrt (1 - ⟪(x : E3), (y : E3)⟫_ℝ) :=
      Real.sqrt_mul zero_le_two _

/-- Continuous real-valued functions on compact `S2` are integrable against `sphereProbMeasure`. -/
lemma integrable_of_continuous_S2 {f : S2 → ℝ} (hf : Continuous f) :
    Integrable f sphereProbMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Welch / zonal moment-excess theorem on `S²`:
for every finite sequence `x : Fin N → S2` (`N ≥ 1`) and every `m : ℕ`,
`(even m ? 1 / (m + 1) : 0) ≤ (1 / N²) ∑_{j, k} ⟪x_j, x_k⟫^m`. -/
theorem welch_moment_excess {N : ℕ} (hN : 1 ≤ N) (x : Fin N → S2) (m : ℕ) :
    (if Even m then 1 / ((m : ℝ) + 1) else 0) ≤
      (1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, ⟪(x j : E3), (x k : E3)⟫_ℝ ^ m := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rcases exists_inner_pow_expansion m with ⟨n_idx, M, hcont, hexp⟩
  let A : Fin n_idx → ℝ := fun i => (1 / (N : ℝ)) * ∑ j : Fin N, M i (x j : E3)
  let B : Fin n_idx → ℝ := fun i => ∫ z : S2, M i (z : E3) ∂sphereProbMeasure
  let Im : ℝ := if Even m then 1 / ((m : ℝ) + 1) else 0
  have hIntM : ∀ i : Fin n_idx, Integrable (fun z : S2 => M i (z : E3)) sphereProbMeasure :=
    fun i => integrable_of_continuous_S2 ((hcont i).comp continuous_subtype_val)
  have hcross_pt : ∀ v : S2, ∑ i : Fin n_idx, M i (v : E3) * B i = Im := by
    intro v
    have hsum_int :
        ∑ i : Fin n_idx, M i (v : E3) * B i =
          ∫ z : S2, (∑ i : Fin n_idx, M i (v : E3) * M i (z : E3)) ∂sphereProbMeasure := by
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [MeasureTheory.integral_const_mul]
      · intro i _
        exact (hIntM i).const_mul (M i (v : E3))
    rw [hsum_int]
    have hcongr :
        (fun z : S2 => ∑ i : Fin n_idx, M i (v : E3) * M i (z : E3)) =
          (fun z : S2 => ⟪(z : E3), (v : E3)⟫_ℝ ^ m) := by
      ext z
      rw [← hexp (v : E3) (z : E3), real_inner_comm (v : E3) (z : E3)]
    rw [hcongr,
      integral_zonal_sphereProbMeasure (norm_eq_of_mem_sphere v) (continuous_pow m),
      integral_pow_symm m]
  have hAA :
      ∑ i : Fin n_idx, (A i) ^ 2 =
        (1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, ⟪(x j : E3), (x k : E3)⟫_ℝ ^ m := by
    have h1 :
        ∑ i : Fin n_idx, (A i) ^ 2 =
          (1 / (N : ℝ) ^ 2) *
            ∑ i : Fin n_idx, ∑ j : Fin N, ∑ k : Fin N, M i (x j : E3) * M i (x k : E3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [A]
      rw [mul_pow, sq (∑ j : Fin N, _), Finset.sum_mul_sum]
      ring
    rw [h1]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => (hexp (x j : E3) (x k : E3)).symm
  have hAB : ∑ i : Fin n_idx, A i * B i = Im := by
    have h1 :
        ∑ i : Fin n_idx, A i * B i =
          (1 / (N : ℝ)) * ∑ j : Fin N, ∑ i : Fin n_idx, M i (x j : E3) * B i := by
      calc
        ∑ i : Fin n_idx, ((1 / (N : ℝ)) * ∑ j : Fin N, M i (x j : E3)) * B i
            = ∑ i : Fin n_idx, (1 / (N : ℝ)) * ∑ j : Fin N, M i (x j : E3) * B i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [mul_assoc, Finset.sum_mul]
        _ = (1 / (N : ℝ)) * ∑ i : Fin n_idx, ∑ j : Fin N, M i (x j : E3) * B i :=
              (Finset.mul_sum _ _ _).symm
        _ = (1 / (N : ℝ)) * ∑ j : Fin N, ∑ i : Fin n_idx, M i (x j : E3) * B i := by
              rw [Finset.sum_comm]
    rw [h1]
    simp_rw [hcross_pt]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNpos.ne']
  have hBB : ∑ i : Fin n_idx, (B i) ^ 2 = Im := by
    have h1 :
        ∑ i : Fin n_idx, (B i) ^ 2 =
          ∫ v : S2, (∑ i : Fin n_idx, M i (v : E3) * B i) ∂sphereProbMeasure := by
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [B]
        rw [sq, ← MeasureTheory.integral_mul_const]
      · intro i _
        exact (hIntM i).mul_const (B i)
    rw [h1]
    simp_rw [hcross_pt]
    simp
  have hnonneg : 0 ≤ ∑ i : Fin n_idx, (A i - B i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexpand :
      ∑ i : Fin n_idx, (A i - B i) ^ 2 =
        (∑ i : Fin n_idx, (A i) ^ 2) - 2 * (∑ i : Fin n_idx, A i * B i) + ∑ i : Fin n_idx, (B i) ^ 2 := by
    have : ∀ i : Fin n_idx, (A i - B i) ^ 2 = (A i) ^ 2 - 2 * (A i * B i) + (B i) ^ 2 := fun _ => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand, hAA, hAB, hBB] at hnonneg
  dsimp [Im] at hnonneg
  linarith

/-! ### Part 2: Elementary 1D Kernel & Stolarsky's Invariance Principle -/

/-- Closed-cap 1D indicator minus linear area fraction: `1_{t ≤ a} - (1 - t) / 2`. -/
noncomputable def capStepClosed (a t : ℝ) : ℝ :=
  (if t ≤ a then (1 : ℝ) else 0) - (1 - t) / 2

/-- Open-cap 1D indicator minus linear area fraction: `1_{t < a} - (1 - t) / 2`. -/
noncomputable def capStepOpen (a t : ℝ) : ℝ :=
  (if t < a then (1 : ℝ) else 0) - (1 - t) / 2

lemma measurable_capStepClosed (a : ℝ) : Measurable (capStepClosed a) :=
  (Measurable.ite measurableSet_Iic measurable_const measurable_const).sub (by fun_prop)

lemma measurable_capStepOpen (a : ℝ) : Measurable (capStepOpen a) :=
  (Measurable.ite measurableSet_Iio measurable_const measurable_const).sub (by fun_prop)

lemma abs_capStepClosed_le_two (a : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |capStepClosed a t| ≤ 2 := by
  unfold capStepClosed
  split_ifs <;> · rw [abs_le]; constructor <;> linarith [ht.1, ht.2]

lemma abs_capStepOpen_le_two (a : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |capStepOpen a t| ≤ 2 := by
  unfold capStepOpen
  split_ifs <;> · rw [abs_le]; constructor <;> linarith [ht.1, ht.2]

lemma intervalIntegrable_capStepClosed_mul (a b : ℝ) (p q : ℝ) (hpq : p ≤ q)
    (hp : -1 ≤ p) (hq : q ≤ 1) :
    IntervalIntegrable (fun t => capStepClosed a t * capStepClosed b t) volume p q := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
  refine Integrable.of_mem_Icc (-4) 4
    ((measurable_capStepClosed a).mul (measurable_capStepClosed b)).aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨hp.trans ht.1.le, ht.2.trans hq⟩
  have hbound : |capStepClosed a t * capStepClosed b t| ≤ 4 := by
    rw [abs_mul]
    calc
      |capStepClosed a t| * |capStepClosed b t| ≤ 2 * 2 :=
        mul_le_mul (abs_capStepClosed_le_two a htIcc) (abs_capStepClosed_le_two b htIcc)
          (abs_nonneg _) zero_le_two
      _ = 4 := by norm_num
  exact abs_le.mp hbound

/-- Exact 1D Stolarsky covariance kernel identity:
for all `a, b ∈ [-1, 1]`,
`∫ t in (-1)..1, (1_{t ≤ a} - (1-t)/2) * (1_{t ≤ b} - (1-t)/2) = 1/6 + (a² + b²)/4 - |a - b|/2`. -/
lemma integral_capStepClosed_mul {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    (∫ t in (-1 : ℝ)..1, capStepClosed a t * capStepClosed b t) =
      (1 / 6 : ℝ) + (a ^ 2 + b ^ 2) / 4 - |a - b| / 2 := by
  have hordered : ∀ u v : ℝ, -1 ≤ u → u ≤ v → v ≤ 1 →
      (∫ t in (-1 : ℝ)..1, capStepClosed u t * capStepClosed v t) =
        (1 / 6 : ℝ) + (u ^ 2 + v ^ 2) / 4 - (v - u) / 2 := by
    intro u v hu huv hv
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (a := -1) (b := u) (c := 1)
      (intervalIntegrable_capStepClosed_mul u v (-1) u hu (le_refl _) (huv.trans hv))
      (intervalIntegrable_capStepClosed_mul u v u 1 (huv.trans hv) hu (le_refl _))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (a := u) (b := v) (c := 1)
      (intervalIntegrable_capStepClosed_mul u v u v huv hu hv)
      (intervalIntegrable_capStepClosed_mul u v v 1 hv (hu.trans huv) (le_refl _))
    have hI1 :
        (∫ t in (-1 : ℝ)..u, capStepClosed u t * capStepClosed v t) =
          (1 + 3 * u + 3 * u ^ 2 + u ^ 3) / 12 := by
      rw [intervalIntegral.integral_of_le hu]
      have hcongr :
          (∫ t in Set.Ioc (-1 : ℝ) u, capStepClosed u t * capStepClosed v t) =
            ∫ t in Set.Ioc (-1 : ℝ) u, ((1 / 4 : ℝ) + (1 / 2 : ℝ) * t + (1 / 4 : ℝ) * t ^ 2) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        have htu : t ≤ u := ht.2
        have htv : t ≤ v := htu.trans huv
        unfold capStepClosed
        rw [if_pos htu, if_pos htv]
        ring
      rw [hcongr, ← intervalIntegral.integral_of_le hu]
      have hint1 : IntervalIntegrable (fun _ : ℝ => (1 / 4 : ℝ)) volume (-1) u :=
        intervalIntegrable_const
      have hint2 : IntervalIntegrable (fun t : ℝ => (1 / 2 : ℝ) * t) volume (-1) u :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have hint3 : IntervalIntegrable (fun t : ℝ => (1 / 4 : ℝ) * t ^ 2) volume (-1) u :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
        intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul,
        show (fun x : ℝ => x) = (fun x : ℝ => x ^ 1) by ext x; simp,
        integral_pow,
        intervalIntegral.integral_const_mul, integral_pow]
      ring
    have hI2 :
        (∫ t in u..v, capStepClosed u t * capStepClosed v t) =
          (-3 * (v - u) + v ^ 3 - u ^ 3) / 12 := by
      rw [intervalIntegral.integral_of_le huv]
      have hcongr :
          (∫ t in Set.Ioc u v, capStepClosed u t * capStepClosed v t) =
            ∫ t in Set.Ioc u v, (-(1 / 4 : ℝ) + (1 / 4 : ℝ) * t ^ 2) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        have hnotu : ¬ t ≤ u := not_le.mpr ht.1
        have htv : t ≤ v := ht.2
        unfold capStepClosed
        rw [if_neg hnotu, if_pos htv]
        ring
      have hint1 : IntervalIntegrable (fun _ : ℝ => -(1 / 4 : ℝ)) volume u v :=
        intervalIntegrable_const
      have hint2 : IntervalIntegrable (fun t : ℝ => (1 / 4 : ℝ) * t ^ 2) volume u v :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      rw [hcongr, ← intervalIntegral.integral_of_le huv,
        intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul, integral_pow]
      ring
    have hI3 :
        (∫ t in v..(1 : ℝ), capStepClosed u t * capStepClosed v t) =
          (1 - 3 * v + 3 * v ^ 2 - v ^ 3) / 12 := by
      rw [intervalIntegral.integral_of_le hv]
      have hcongr :
          (∫ t in Set.Ioc v (1 : ℝ), capStepClosed u t * capStepClosed v t) =
            ∫ t in Set.Ioc v (1 : ℝ), ((1 / 4 : ℝ) - (1 / 2 : ℝ) * t + (1 / 4 : ℝ) * t ^ 2) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        have hnotu : ¬ t ≤ u := not_le.mpr (huv.trans_lt ht.1)
        have hnotv : ¬ t ≤ v := not_le.mpr ht.1
        unfold capStepClosed
        rw [if_neg hnotu, if_neg hnotv]
        ring
      rw [hcongr, ← intervalIntegral.integral_of_le hv]
      have hint1 : IntervalIntegrable (fun _ : ℝ => (1 / 4 : ℝ)) volume v 1 :=
        intervalIntegrable_const
      have hint2 : IntervalIntegrable (fun t : ℝ => (1 / 2 : ℝ) * t) volume v 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have hint3 : IntervalIntegrable (fun t : ℝ => (1 / 4 : ℝ) * t ^ 2) volume v 1 :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hint1.sub hint2) hint3,
        intervalIntegral.integral_sub hint1 hint2,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul,
        show (fun x : ℝ => x) = (fun x : ℝ => x ^ 1) by ext x; simp,
        integral_pow,
        intervalIntegral.integral_const_mul, integral_pow]
      ring
    linarith
  rcases le_total a b with hab | hba
  · rw [hordered a b ha.1 hab hb.2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  · have hcomm :
        (∫ t in (-1 : ℝ)..1, capStepClosed a t * capStepClosed b t) =
          ∫ t in (-1 : ℝ)..1, capStepClosed b t * capStepClosed a t := by
      refine intervalIntegral.integral_congr fun t _ => mul_comm _ _
    rw [hcomm, hordered b a hb.1 hba ha.2, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

/-- Unnormalized closed-cap discrepancy `G_cl(z, t) = ∑_j (1_{t ≤ ⟪x_j, z⟫} - (1 - t)/2)`. -/
noncomputable def unnormDiscClosed {N : ℕ} (x : Fin N → S2) (z : S2) (t : ℝ) : ℝ :=
  ∑ j : Fin N, capStepClosed ⟪(x j : E3), (z : E3)⟫_ℝ t

/-- Unnormalized open-cap discrepancy `G_op(z, t) = ∑_j (1_{t < ⟪x_j, z⟫} - (1 - t)/2)`. -/
noncomputable def unnormDiscOpen {N : ℕ} (x : Fin N → S2) (z : S2) (t : ℝ) : ℝ :=
  ∑ j : Fin N, capStepOpen ⟪(x j : E3), (z : E3)⟫_ℝ t

lemma integral_unnormDiscOpen_sq_eq_closed {N : ℕ} (x : Fin N → S2) (z : S2) :
    (∫ t in (-1 : ℝ)..1, (unnormDiscOpen x z t) ^ 2) =
      ∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t) ^ 2 := by
  let S_pts : Finset ℝ := Finset.univ.image (fun j : Fin N => ⟪(x j : E3), (z : E3)⟫_ℝ)
  have hzero : volume (S_pts : Set ℝ) = 0 :=
    (Finset.finite_toSet S_pts).measure_zero volume
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ (S_pts : Set ℝ) :=
    ae_iff.mpr (by simpa using hzero)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with t ht _
  unfold unnormDiscOpen unnormDiscClosed capStepOpen capStepClosed
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hne : t ≠ ⟪(x j : E3), (z : E3)⟫_ℝ := by
    intro heq
    apply ht
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨j, Finset.mem_univ j, heq.symm⟩
  have hiff : (t < ⟪(x j : E3), (z : E3)⟫_ℝ) ↔ (t ≤ ⟪(x j : E3), (z : E3)⟫_ℝ) :=
    ⟨le_of_lt, fun hle => lt_of_le_of_ne hle hne⟩
  simp [hiff]

lemma intervalIntegrable_fun_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [intervalIntegrable_const]
  | @insert j s' hj ih =>
      have h1 : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j s')
      have h2 : IntervalIntegrable (fun t => ∑ i ∈ s', f i t) volume a b :=
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hadd := h1.add h2
      simpa only [Finset.sum_insert hj, Pi.add_apply] using hadd

lemma intervalIntegrable_unnormDiscClosed_sq {N : ℕ} (x : Fin N → S2) (z : S2) :
    IntervalIntegrable (fun t => (unnormDiscClosed x z t) ^ 2) volume (-1) 1 := by
  have heq :
      (fun t => (unnormDiscClosed x z t) ^ 2) =
        fun t => ∑ j : Fin N, ∑ k : Fin N,
          capStepClosed ⟪(x j : E3), (z : E3)⟫_ℝ t *
            capStepClosed ⟪(x k : E3), (z : E3)⟫_ℝ t := by
    ext t
    unfold unnormDiscClosed
    rw [sq, Finset.sum_mul_sum]
  rw [heq]
  exact intervalIntegrable_fun_sum Finset.univ fun j _ =>
    intervalIntegrable_fun_sum Finset.univ fun k _ =>
      intervalIntegrable_capStepClosed_mul _ _ (-1) 1 (by norm_num) (le_refl _) (le_refl _)

lemma intervalIntegrable_unnormDiscOpen_sq {N : ℕ} (x : Fin N → S2) (z : S2) :
    IntervalIntegrable (fun t => (unnormDiscOpen x z t) ^ 2) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hmeas : Measurable (fun t => (unnormDiscOpen x z t) ^ 2) := by
    unfold unnormDiscOpen
    exact (Finset.measurable_sum Finset.univ fun j _ => measurable_capStepOpen _).pow_const 2
  refine Integrable.of_mem_Icc 0 ((2 * (N : ℝ)) ^ 2) hmeas.aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  refine ⟨sq_nonneg _, ?_⟩
  have habs : |unnormDiscOpen x z t| ≤ 2 * (N : ℝ) := by
    unfold unnormDiscOpen
    calc
      |∑ j : Fin N, capStepOpen ⟪(x j : E3), (z : E3)⟫_ℝ t|
          ≤ ∑ j : Fin N, |capStepOpen ⟪(x j : E3), (z : E3)⟫_ℝ t| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, (2 : ℝ) :=
            Finset.sum_le_sum fun j _ => abs_capStepOpen_le_two _ htIcc
      _ = 2 * (N : ℝ) := by simp [mul_comm]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Pointwise-in-`z` evaluation of the `t`-integral of `(unnormDiscClosed x z t)^2`. -/
lemma integral_t_unnormDiscClosed_sq {N : ℕ} (x : Fin N → S2) (z : S2) :
    (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t) ^ 2) =
      ∑ j : Fin N, ∑ k : Fin N,
        ((1 / 6 : ℝ) +
          (⟪(x j : E3), (z : E3)⟫_ℝ ^ 2 + ⟪(x k : E3), (z : E3)⟫_ℝ ^ 2) / 4 -
          |⟪(x j : E3) - (x k : E3), (z : E3)⟫_ℝ| / 2) := by
  have heq :
      (fun t => (unnormDiscClosed x z t) ^ 2) =
        fun t => ∑ j : Fin N, ∑ k : Fin N,
          capStepClosed ⟪(x j : E3), (z : E3)⟫_ℝ t *
            capStepClosed ⟪(x k : E3), (z : E3)⟫_ℝ t := by
    ext t
    unfold unnormDiscClosed
    rw [sq, Finset.sum_mul_sum]
  rw [heq, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_capStepClosed_mul (inner_mem_Icc_of_S2 (x j) z) (inner_mem_Icc_of_S2 (x k) z),
        inner_sub_left]
    · intro k _
      exact intervalIntegrable_capStepClosed_mul _ _ (-1) 1 (by norm_num) (le_refl _) (le_refl _)
  · intro j _
    exact intervalIntegrable_fun_sum Finset.univ fun k _ =>
      intervalIntegrable_capStepClosed_mul _ _ (-1) 1 (by norm_num) (le_refl _) (le_refl _)

lemma integral_abs_inner_S2 (v : E3) :
    (∫ z : S2, |⟪v, (z : E3)⟫_ℝ| ∂sphereProbMeasure) = (1 / 2 : ℝ) * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let c : E3 := ‖v‖⁻¹ • v
    have hc : ‖c‖ = 1 := by
      simp [c, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hv_eq : v = ‖v‖ • c := by
      dsimp [c]
      rw [smul_inv_smul₀ hpos.ne']
    have hcongr :
        (fun z : S2 => |⟪v, (z : E3)⟫_ℝ|) =
          fun z : S2 => ‖v‖ * |⟪(z : E3), c⟫_ℝ| := by
      ext z
      calc
        |⟪v, (z : E3)⟫_ℝ| = |⟪‖v‖ • c, (z : E3)⟫_ℝ| := by rw [← hv_eq]
        _ = ‖v‖ * |⟪(z : E3), c⟫_ℝ| := by
            rw [real_inner_smul_left, abs_mul, abs_of_pos hpos, real_inner_comm c (z : E3)]
    rw [hcongr, MeasureTheory.integral_const_mul, integral_zonal_sphereProbMeasure hc continuous_abs]
    have habs_int : ∫ s in (-1 : ℝ)..1, |s| = 1 := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := -1) (b := 0) (c := 1)
        (continuous_abs.intervalIntegrable (μ := volume) (-1) 0)
        (continuous_abs.intervalIntegrable (μ := volume) 0 1)
      have h1 : ∫ s in (-1 : ℝ)..0, |s| = ∫ s in (-1 : ℝ)..0, -s := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num)]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs => abs_of_nonpos hs.2
      have h2 : ∫ s in (0 : ℝ)..1, |s| = ∫ s in (0 : ℝ)..1, s := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num)]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs => abs_of_pos hs.1
      have hid : (fun s : ℝ => s) = fun s : ℝ => s ^ 1 := by ext s; simp
      rw [← hsplit, h1, h2, intervalIntegral.integral_neg, hid, integral_pow]
      norm_num
    rw [habs_int]
    ring

/-- Stolarsky's Invariance Principle on `S²` for unnormalized closed spherical caps:
`∫ z : S2, (∫ t in (-1)..1, G_cl(z, t)^2) ∂σ(z) = (1/4) * ((4/3) * N^2 - ∑_{j,k} ‖x_j - x_k‖)`. -/
theorem stolarsky_invariance_unnormClosed {N : ℕ} (x : Fin N → S2) :
    (∫ z : S2, (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t) ^ 2) ∂sphereProbMeasure) =
      (1 / 4 : ℝ) * (((4 / 3 : ℝ) * (N : ℝ) ^ 2) -
        ∑ j : Fin N, ∑ k : Fin N, ‖(x j : E3) - (x k : E3)‖) := by
  simp_rw [integral_t_unnormDiscClosed_sq]
  rw [MeasureTheory.integral_finsetSum]
  · have hpair : ∀ j k : Fin N,
        (∫ z : S2,
          ((1 / 6 : ℝ) +
            (⟪(x j : E3), (z : E3)⟫_ℝ ^ 2 + ⟪(x k : E3), (z : E3)⟫_ℝ ^ 2) / 4 -
            |⟪(x j : E3) - (x k : E3), (z : E3)⟫_ℝ| / 2) ∂sphereProbMeasure) =
          (1 / 3 : ℝ) - (1 / 4 : ℝ) * ‖(x j : E3) - (x k : E3)‖ := by
      intro j k
      have hsq_int : ∀ y : S2,
          (∫ z : S2, ⟪(y : E3), (z : E3)⟫_ℝ ^ 2 ∂sphereProbMeasure) = (1 / 3 : ℝ) := by
        intro y
        have hc :
            (fun z : S2 => ⟪(y : E3), (z : E3)⟫_ℝ ^ 2) =
              fun z : S2 => ⟪(z : E3), (y : E3)⟫_ℝ ^ 2 := by
          ext z; rw [real_inner_comm]
        rw [hc, integral_zonal_sphereProbMeasure (norm_eq_of_mem_sphere y) (continuous_pow 2),
          integral_pow]
        norm_num
      have hI1 : Integrable (fun _ : S2 => (1 / 6 : ℝ)) sphereProbMeasure :=
        integrable_const _
      have hI2 : Integrable
          (fun z : S2 => (⟪(x j : E3), (z : E3)⟫_ℝ ^ 2 + ⟪(x k : E3), (z : E3)⟫_ℝ ^ 2) / 4)
          sphereProbMeasure :=
        integrable_of_continuous_S2 (by fun_prop)
      have hI3 : Integrable
          (fun z : S2 => |⟪(x j : E3) - (x k : E3), (z : E3)⟫_ℝ| / 2)
          sphereProbMeasure :=
        integrable_of_continuous_S2 (by fun_prop)
      have hI12 : Integrable
          (fun z : S2 =>
            (1 / 6 : ℝ) + (⟪(x j : E3), (z : E3)⟫_ℝ ^ 2 + ⟪(x k : E3), (z : E3)⟫_ℝ ^ 2) / 4)
          sphereProbMeasure :=
        integrable_of_continuous_S2 (by fun_prop)
      rw [integral_sub hI12 hI3, integral_add hI1 hI2]
      have hmid :
          (∫ z : S2,
            (⟪(x j : E3), (z : E3)⟫_ℝ ^ 2 + ⟪(x k : E3), (z : E3)⟫_ℝ ^ 2) / 4
              ∂sphereProbMeasure) = (1 / 6 : ℝ) := by
        rw [MeasureTheory.integral_div,
          integral_add (integrable_of_continuous_S2 (by fun_prop))
            (integrable_of_continuous_S2 (by fun_prop)),
          hsq_int (x j), hsq_int (x k)]
        norm_num
      have hlast :
          (∫ z : S2, |⟪(x j : E3) - (x k : E3), (z : E3)⟫_ℝ| / 2 ∂sphereProbMeasure) =
            (1 / 4 : ℝ) * ‖(x j : E3) - (x k : E3)‖ := by
        rw [MeasureTheory.integral_div, integral_abs_inner_S2]
        ring
      rw [hmid, hlast]
      simp only [MeasureTheory.integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    have houter : ∀ j : Fin N,
        (∫ z : S2,
          (∑ k : Fin N,
            ((1 / 6 : ℝ) +
              (⟪(x j : E3), (z : E3)⟫_ℝ ^ 2 + ⟪(x k : E3), (z : E3)⟫_ℝ ^ 2) / 4 -
              |⟪(x j : E3) - (x k : E3), (z : E3)⟫_ℝ| / 2)) ∂sphereProbMeasure) =
          ∑ k : Fin N, ((1 / 3 : ℝ) - (1 / 4 : ℝ) * ‖(x j : E3) - (x k : E3)‖) := by
      intro j
      rw [MeasureTheory.integral_finsetSum]
      · exact Finset.sum_congr rfl fun k _ => hpair j k
      · intro k _
        exact integrable_of_continuous_S2 (by fun_prop)
    simp_rw [houter, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  · intro j _
    exact integrable_of_continuous_S2 (by fun_prop)

/-- Evaluation `(1 / 2) * ∫ s in (-1)..1, √(1 - s) = 2 * √2 / 3`. -/
lemma half_integral_sqrt_one_sub :
    (1 / 2 : ℝ) * (∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s)) = 2 * Real.sqrt 2 / 3 := by
  let F : ℝ → ℝ := fun s => -(2 / 3 : ℝ) * ((1 - s) * Real.sqrt (1 - s))
  -- Evaluate via substitution w = 1 - s on [0, 2]: ∫_0^2 w^(1/2) dw
  rw [intervalIntegral.integral_comp_sub_left (fun w : ℝ => Real.sqrt w) (1 : ℝ)]
  norm_num only [sub_self, sub_neg_eq_add]
  have hcongr :
      (∫ w in (0 : ℝ)..2, Real.sqrt w) = ∫ w in (0 : ℝ)..2, w ^ (1 / 2 : ℝ) :=
    intervalIntegral.integral_congr fun w _ => Real.sqrt_eq_rpow w
  rw [hcongr, integral_rpow (Or.inl (by norm_num))]
  have h0 : (0 : ℝ) ^ ((1 / 2 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
  have h2 : (2 : ℝ) ^ ((1 / 2 : ℝ) + 1) = 2 * Real.sqrt 2 := by
    rw [add_comm, Real.rpow_add two_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [h0, h2]
  ring

/-- Quantitative `L²` lower bound on unnormalized closed-cap discrepancy:
for every `N ≥ 1` and `x : Fin N → S2`,
`(√2 / 96) * √N ≤ ∫ z : S2, (∫ t in (-1)..1, (unnormDiscClosed x z t)^2) ∂sphereProbMeasure`. -/
theorem l2_lower_bound_unnormDiscClosed {N : ℕ} (hN : 1 ≤ N) (x : Fin N → S2) :
    (Real.sqrt 2 / 96) * Real.sqrt (N : ℝ) ≤
      ∫ z : S2, (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t) ^ 2) ∂sphereProbMeasure := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let u : Fin N → Fin N → ℝ := fun j k => ⟪(x j : E3), (x k : E3)⟫_ℝ
  have hdef := key_sqrt_deficit_bound hN u
    (fun j k => inner_mem_Icc_of_S2 (x j) (x k))
    (fun j => inner_self_of_S2 (x j))
    (fun m _ => welch_moment_excess hN x m)
  rw [stolarsky_invariance_unnormClosed]
  have hnorm_sum :
      ∑ j : Fin N, ∑ k : Fin N, ‖(x j : E3) - (x k : E3)‖ =
        Real.sqrt 2 * ∑ j : Fin N, ∑ k : Fin N, Real.sqrt (1 - u j k) := by
    simp_rw [norm_sub_eq_sqrt_two_mul_of_S2, ← Finset.mul_sum]
    rfl
  rw [hnorm_sum]
  rw [half_integral_sqrt_one_sub] at hdef
  -- Multiply hdef by `(√2 / 4) * N^2`!
  have hmul := mul_le_mul_of_nonneg_left hdef
    (show 0 ≤ (Real.sqrt 2 / 4) * (N : ℝ) ^ 2 by positivity)
  have hlhs :
      ((Real.sqrt 2 / 4) * (N : ℝ) ^ 2) * (1 / (24 * (N : ℝ) * Real.sqrt (N : ℝ))) =
        (Real.sqrt 2 / 96) * Real.sqrt (N : ℝ) := by
    have hS : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    have hSsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    field_simp [hNpos.ne', hS]
    nlinarith [hSsq]
  have hrhs :
      ((Real.sqrt 2 / 4) * (N : ℝ) ^ 2) *
          (2 * Real.sqrt 2 / 3 -
            (1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, Real.sqrt (1 - u j k)) =
        (1 / 4 : ℝ) *
          ((4 / 3 : ℝ) * (N : ℝ) ^ 2 -
            Real.sqrt 2 * ∑ j : Fin N, ∑ k : Fin N, Real.sqrt (1 - u j k)) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp [hNpos.ne']
    nlinarith [h2]
  linarith

/-- Pointwise witness theorem for arbitrary indexed families `x : Fin N → S2` (allowing repeats!):
for both closed and open spherical caps, there exist `z ∈ S2` and `t ∈ [-1, 1]` where the
unnormalized cap discrepancy is at least `(1 / 12) * N^(1 / 4)`. -/
theorem exists_witness_unnormDiscClosed {N : ℕ} (hN : 1 ≤ N) (x : Fin N → S2) :
    ∃ z : S2, ∃ t ∈ Set.Icc (-1 : ℝ) 1,
      (1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ |unnormDiscClosed x z t| := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_contra hno
  push Not at hno
  set B : ℝ := (1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  have hB_sq : B ^ 2 = (1 / 144 : ℝ) * Real.sqrt (N : ℝ) := by
    dsimp [B]
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hNpos.le, Real.sqrt_eq_rpow]
    norm_num
  have h1d : ∀ z : S2,
      (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t) ^ 2) ≤ 2 * B ^ 2 := by
    intro z
    have hmono :
        (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t) ^ 2) ≤
          ∫ _t in (-1 : ℝ)..1, B ^ 2 := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_unnormDiscClosed_sq x z) intervalIntegrable_const fun t ht => ?_
      have hlt := (hno z t ht).le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hlt 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hInt_z : Integrable
      (fun z : S2 => ∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t) ^ 2) sphereProbMeasure := by
    have hcont : Continuous
        (fun z : S2 => ∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t) ^ 2) := by
      simp_rw [integral_t_unnormDiscClosed_sq]
      fun_prop
    exact integrable_of_continuous_S2 hcont
  have h2d :
      (∫ z : S2, (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t) ^ 2) ∂sphereProbMeasure) ≤
        2 * B ^ 2 := by
    calc
      (∫ z : S2, (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t) ^ 2) ∂sphereProbMeasure)
          ≤ ∫ _z : S2, (2 * B ^ 2) ∂sphereProbMeasure :=
            integral_mono hInt_z (integrable_const _) h1d
      _ = 2 * B ^ 2 := by simp
  have hlow := l2_lower_bound_unnormDiscClosed hN x
  rw [hB_sq] at h2d
  have hS_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hcmp : Real.sqrt 2 / 96 ≤ 2 * (1 / 144 : ℝ) := by
    have : (Real.sqrt 2 / 96) * Real.sqrt (N : ℝ) ≤ (2 * (1 / 144 : ℝ)) * Real.sqrt (N : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right this hS_pos
  have hfalse : ¬ (Real.sqrt 2 / 96 ≤ (1 / 72 : ℝ)) := by
    intro hle
    have h43 : 3 * Real.sqrt 2 ≤ 4 := by linarith
    have hsq : (3 * Real.sqrt 2) ^ 2 ≤ (4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h43 2
    rw [mul_pow, Real.sq_sqrt zero_le_two] at hsq
    norm_num at hsq
  exact hfalse (by linarith)

theorem exists_witness_unnormDiscOpen {N : ℕ} (hN : 1 ≤ N) (x : Fin N → S2) :
    ∃ z : S2, ∃ t ∈ Set.Icc (-1 : ℝ) 1,
      (1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ |unnormDiscOpen x z t| := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_contra hno
  push Not at hno
  set B : ℝ := (1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  have hB_sq : B ^ 2 = (1 / 144 : ℝ) * Real.sqrt (N : ℝ) := by
    dsimp [B]
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hNpos.le, Real.sqrt_eq_rpow]
    norm_num
  have h1d : ∀ z : S2,
      (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t) ^ 2) ≤ 2 * B ^ 2 := by
    intro z
    rw [← integral_unnormDiscOpen_sq_eq_closed]
    have hmono :
        (∫ t in (-1 : ℝ)..1, (unnormDiscOpen x z t) ^ 2) ≤
          ∫ _t in (-1 : ℝ)..1, B ^ 2 := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_unnormDiscOpen_sq x z) intervalIntegrable_const fun t ht => ?_
      have hlt := (hno z t ht).le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hlt 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hInt_z : Integrable
      (fun z : S2 => ∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t) ^ 2) sphereProbMeasure := by
    have hcont : Continuous
        (fun z : S2 => ∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t) ^ 2) := by
      simp_rw [integral_t_unnormDiscClosed_sq]
      fun_prop
    exact integrable_of_continuous_S2 hcont
  have h2d :
      (∫ z : S2, (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t) ^ 2) ∂sphereProbMeasure) ≤
        2 * B ^ 2 := by
    calc
      (∫ z : S2, (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t) ^ 2) ∂sphereProbMeasure)
          ≤ ∫ _z : S2, (2 * B ^ 2) ∂sphereProbMeasure :=
            integral_mono hInt_z (integrable_const _) h1d
      _ = 2 * B ^ 2 := by simp
  have hlow := l2_lower_bound_unnormDiscClosed hN x
  rw [hB_sq] at h2d
  have hS_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hcmp : Real.sqrt 2 / 96 ≤ 2 * (1 / 144 : ℝ) := by
    have : (Real.sqrt 2 / 96) * Real.sqrt (N : ℝ) ≤ (2 * (1 / 144 : ℝ)) * Real.sqrt (N : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right this hS_pos
  have hfalse : ¬ (Real.sqrt 2 / 96 ≤ (1 / 72 : ℝ)) := by
    intro hle
    have h43 : 3 * Real.sqrt 2 ≤ 4 := by linarith
    have hsq : (3 * Real.sqrt 2) ^ 2 ≤ (4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h43 2
    rw [mul_pow, Real.sq_sqrt zero_le_two] at hsq
    norm_num at hsq
  exact hfalse (by linarith)

end Jsp000821


/-! ## Module: `Jsp000821/MainProof.lean` -/
namespace Jsp000821

/-! ### Non-vacuity: explicit `N`-point subsets of `S²` for every `N : ℕ` -/

/-- Explicit distinct points on the equator of `S²`:
`equatorPt k = (cos(π / (2(k + 2))), sin(π / (2(k + 2))), 0)`. -/
noncomputable def equatorAngle (k : ℕ) : ℝ :=
  Real.pi / (2 * ((k : ℝ) + 2))

noncomputable def equatorPt (k : ℕ) : E3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.cos (equatorAngle k), Real.sin (equatorAngle k), 0]

lemma equatorAngle_mem_Icc (k : ℕ) : equatorAngle k ∈ Set.Icc (0 : ℝ) Real.pi := by
  unfold equatorAngle
  have hden : (2 : ℝ) ≤ 2 * ((k : ℝ) + 2) := by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  refine ⟨by positivity, ?_⟩
  calc
    Real.pi / (2 * ((k : ℝ) + 2)) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hden
    _ ≤ Real.pi := by linarith [Real.pi_pos]

lemma equatorPt_mem_S2 (k : ℕ) : equatorPt k ∈ S2 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖equatorPt k‖ ^ 2 = 1 := by
    rw [norm_sq_E3_coords]
    change (Real.cos (equatorAngle k)) ^ 2 + (Real.sin (equatorAngle k)) ^ 2 + (0 : ℝ) ^ 2 = 1
    rw [Real.cos_sq_add_sin_sq]
    ring
  have h1 : ‖equatorPt k‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using hsq
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h1

lemma equatorPt_injective : Function.Injective equatorPt := by
  intro j k hjk
  have hcos : Real.cos (equatorAngle j) = Real.cos (equatorAngle k) :=
    congrArg (fun v : E3 => v 0) hjk
  have hang : equatorAngle j = equatorAngle k :=
    Real.strictAntiOn_cos.injOn (equatorAngle_mem_Icc j) (equatorAngle_mem_Icc k) hcos
  unfold equatorAngle at hang
  have hdj : (0 : ℝ) < 2 * ((j : ℝ) + 2) := by positivity
  have hdk : (0 : ℝ) < 2 * ((k : ℝ) + 2) := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hden_eq : 2 * ((j : ℝ) + 2) = 2 * ((k : ℝ) + 2) := by
    rw [div_eq_div_iff hdj.ne' hdk.ne'] at hang
    exact mul_left_cancel₀ hpi hang.symm
  have hcast : (j : ℝ) = (k : ℝ) := by linarith
  exact Nat.cast_injective hcast

/-- Every natural number `N` is realized as the cardinality of a finite subset `P ⊆ S²`. -/
theorem exists_finset_S2_card (N : ℕ) :
    ∃ P : Finset E3, (P : Set E3) ⊆ S2 ∧ P.card = N := by
  refine ⟨(Finset.range N).image equatorPt, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_image] at hp
    rcases hp with ⟨k, _, rfl⟩
    exact equatorPt_mem_S2 k
  · rw [Finset.card_image_of_injective _ equatorPt_injective, Finset.card_range]

/-! ### Exact equivalence between `Finset E3` cap discrepancy and indexed `unnormDisc` -/

lemma capDiscrepancyAt_eq_abs_unnormDiscClosed (P : Finset E3) (hP : (P : Set E3) ⊆ S2)
    (e : Fin P.card ≃ {p // p ∈ P}) (z : S2) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    capDiscrepancyAt P (z : E3) t =
      |unnormDiscClosed (fun j => ⟨(e j).1, hP (e j).2⟩) z t| := by
  classical
  unfold capDiscrepancyAt
  rw [surfaceAreaFrac_closedCap (norm_eq_of_mem_sphere z) t, capAreaFormula_of_mem_Icc ht]
  have hinter :
      (P : Set E3) ∩ closedCap (z : E3) t =
        ((P.filter (fun p => t ≤ ⟪p, (z : E3)⟫_ℝ) : Finset E3) : Set E3) := by
    ext p
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, closedCap, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hp, _, hle⟩ => ⟨hp, hle⟩, fun ⟨hp, hle⟩ => ⟨hp, hP hp, hle⟩⟩
  rw [hinter, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  have hsum_P :
      (∑ p ∈ P, if t ≤ ⟪p, (z : E3)⟫_ℝ then (1 : ℝ) else 0) =
        ∑ j : Fin P.card, if t ≤ ⟪((e j).1 : E3), (z : E3)⟫_ℝ then (1 : ℝ) else 0 := by
    rw [← Finset.sum_coe_sort P (fun p => if t ≤ ⟪p, (z : E3)⟫_ℝ then (1 : ℝ) else 0),
      ← Equiv.sum_comp e (fun q : {p // p ∈ P} => if t ≤ ⟪q.1, (z : E3)⟫_ℝ then (1 : ℝ) else 0)]
  have hcard :
      (P.card : ℝ) * ((1 - t) / 2) = ∑ _j : Fin P.card, (1 - t) / 2 := by
    simp
  rw [hsum_P, hcard, ← Finset.sum_sub_distrib]
  rfl

lemma openCapDiscrepancyAt_eq_abs_unnormDiscOpen (P : Finset E3) (hP : (P : Set E3) ⊆ S2)
    (e : Fin P.card ≃ {p // p ∈ P}) (z : S2) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    openCapDiscrepancyAt P (z : E3) t =
      |unnormDiscOpen (fun j => ⟨(e j).1, hP (e j).2⟩) z t| := by
  classical
  unfold openCapDiscrepancyAt
  rw [surfaceAreaFrac_openCap (norm_eq_of_mem_sphere z) t, capAreaFormula_of_mem_Icc ht]
  have hinter :
      (P : Set E3) ∩ openCap (z : E3) t =
        ((P.filter (fun p => t < ⟪p, (z : E3)⟫_ℝ) : Finset E3) : Set E3) := by
    ext p
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, openCap, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hp, _, hlt⟩ => ⟨hp, hlt⟩, fun ⟨hp, hlt⟩ => ⟨hp, hP hp, hlt⟩⟩
  rw [hinter, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  have hsum_P :
      (∑ p ∈ P, if t < ⟪p, (z : E3)⟫_ℝ then (1 : ℝ) else 0) =
        ∑ j : Fin P.card, if t < ⟪((e j).1 : E3), (z : E3)⟫_ℝ then (1 : ℝ) else 0 := by
    rw [← Finset.sum_coe_sort P (fun p => if t < ⟪p, (z : E3)⟫_ℝ then (1 : ℝ) else 0),
      ← Equiv.sum_comp e (fun q : {p // p ∈ P} => if t < ⟪q.1, (z : E3)⟫_ℝ then (1 : ℝ) else 0)]
  have hcard :
      (P.card : ℝ) * ((1 - t) / 2) = ∑ _j : Fin P.card, (1 - t) / 2 := by
    simp
  rw [hsum_P, hcard, ← Finset.sum_sub_distrib]
  rfl

lemma bddAbove_capDiscrepancySet (P : Finset E3) :
    BddAbove {d : ℝ | ∃ c ∈ S2, ∃ t ∈ Set.Icc (-1 : ℝ) 1, d = capDiscrepancyAt P c t} := by
  refine ⟨2 * (P.card : ℝ), ?_⟩
  rintro d ⟨c, hc, t, ht, rfl⟩
  unfold capDiscrepancyAt
  have hc_norm : ‖c‖ = 1 := by simpa [S2, mem_sphere_zero_iff_norm] using hc
  rw [surfaceAreaFrac_closedCap hc_norm t, capAreaFormula_of_mem_Icc ht]
  have hncard_le : (((P : Set E3) ∩ closedCap c t).ncard : ℝ) ≤ (P.card : ℝ) := by
    have hnat : ((P : Set E3) ∩ closedCap c t).ncard ≤ P.card := by
      calc
        ((P : Set E3) ∩ closedCap c t).ncard ≤ (P : Set E3).ncard :=
          Set.ncard_le_ncard Set.inter_subset_left (Finset.finite_toSet P)
        _ = P.card := Set.ncard_coe_finset P
    exact_mod_cast hnat
  have harea_le : (1 - t) / 2 ≤ 1 := by linarith [ht.1]
  have harea_nn : 0 ≤ (1 - t) / 2 := by linarith [ht.2]
  have hprod_le : (P.card : ℝ) * ((1 - t) / 2) ≤ (P.card : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) harea_le
  have hprod_nn : 0 ≤ (P.card : ℝ) * ((1 - t) / 2) :=
    mul_nonneg (Nat.cast_nonneg _) harea_nn
  have hncard_nn : (0 : ℝ) ≤ (((P : Set E3) ∩ closedCap c t).ncard : ℝ) :=
    Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-! ### Quantitative Schmidt–Beck `N^(1/4)` Lower Bounds -/

/-- Quantitative Schmidt–Beck witness theorem for closed spherical caps:
every finite subset `P ⊆ S²` with `|P| ≥ 1` admits a closed spherical cap `C(c, t)` (`c ∈ S²`,
`t ∈ [-1, 1]`) with discrepancy at least `(1 / 12) · |P|^(1 / 4)`. -/
theorem schmidt_beck_witness_closed {P : Finset E3} (hP : (P : Set E3) ⊆ S2)
    (hcard : 1 ≤ P.card) :
    ∃ c ∈ S2, ∃ t ∈ Set.Icc (-1 : ℝ) 1,
      (1 / 12 : ℝ) * (P.card : ℝ) ^ (1 / 4 : ℝ) ≤ capDiscrepancyAt P c t := by
  let e : Fin P.card ≃ {p // p ∈ P} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let x : Fin P.card → S2 := fun j => ⟨(e j).1, hP (e j).2⟩
  obtain ⟨z, t, ht, hbound⟩ := exists_witness_unnormDiscClosed hcard x
  refine ⟨(z : E3), z.2, t, ht, ?_⟩
  rwa [capDiscrepancyAt_eq_abs_unnormDiscClosed P hP e z ht]

/-- Quantitative Schmidt–Beck witness theorem for open spherical caps:
every finite subset `P ⊆ S²` with `|P| ≥ 1` admits an open spherical cap `C°(c, t)` (`c ∈ S²`,
`t ∈ [-1, 1]`) with discrepancy at least `(1 / 12) · |P|^(1 / 4)`. -/
theorem schmidt_beck_witness_open {P : Finset E3} (hP : (P : Set E3) ⊆ S2)
    (hcard : 1 ≤ P.card) :
    ∃ c ∈ S2, ∃ t ∈ Set.Icc (-1 : ℝ) 1,
      (1 / 12 : ℝ) * (P.card : ℝ) ^ (1 / 4 : ℝ) ≤ openCapDiscrepancyAt P c t := by
  let e : Fin P.card ≃ {p // p ∈ P} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let x : Fin P.card → S2 := fun j => ⟨(e j).1, hP (e j).2⟩
  obtain ⟨z, t, ht, hbound⟩ := exists_witness_unnormDiscOpen hcard x
  refine ⟨(z : E3), z.2, t, ht, ?_⟩
  rwa [openCapDiscrepancyAt_eq_abs_unnormDiscOpen P hP e z ht]

/-- Quantitative Schmidt–Beck witness theorem with explicit Archimedes formula `(1 - t) / 2`. -/
theorem schmidt_beck_formula_witness {P : Finset E3} (hP : (P : Set E3) ⊆ S2)
    (hcard : 1 ≤ P.card) :
    ∃ c ∈ S2, ∃ t ∈ Set.Icc (-1 : ℝ) 1,
      (1 / 12 : ℝ) * (P.card : ℝ) ^ (1 / 4 : ℝ) ≤
        |(((P : Set E3) ∩ closedCap c t).ncard : ℝ) - (P.card : ℝ) * ((1 - t) / 2)| := by
  obtain ⟨c, hc, t, ht, hbound⟩ := schmidt_beck_witness_closed hP hcard
  have hc_norm : ‖c‖ = 1 := by simpa [S2, mem_sphere_zero_iff_norm] using hc
  unfold capDiscrepancyAt at hbound
  rw [surfaceAreaFrac_closedCap hc_norm t, capAreaFormula_of_mem_Icc ht] at hbound
  exact ⟨c, hc, t, ht, hbound⟩

/-- Quantitative lower bound on the supremum spherical-cap discrepancy `capDiscrepancy P`. -/
theorem schmidt_beck_capDiscrepancy_lower_bound {P : Finset E3} (hP : (P : Set E3) ⊆ S2)
    (hcard : 1 ≤ P.card) :
    (1 / 12 : ℝ) * (P.card : ℝ) ^ (1 / 4 : ℝ) ≤ capDiscrepancy P := by
  obtain ⟨c, hc, t, ht, hbound⟩ := schmidt_beck_witness_closed hP hcard
  unfold capDiscrepancy
  exact hbound.trans (le_csSup (bddAbove_capDiscrepancySet P) ⟨c, hc, t, ht, rfl⟩)

/-- Quantitative lower bound on the extremal `N`-point discrepancy `minCapDiscrepancy N`. -/
theorem schmidt_beck_minCapDiscrepancy_lower_bound {N : ℕ} (hN : 1 ≤ N) :
    (1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ minCapDiscrepancy N := by
  unfold minCapDiscrepancy
  obtain ⟨P₀, hP₀_sub, hP₀_card⟩ := exists_finset_S2_card N
  refine le_csInf ⟨capDiscrepancy P₀, P₀, hP₀_sub, hP₀_card, rfl⟩ ?_
  rintro D ⟨P, hP_sub, hP_card, rfl⟩
  rw [← hP_card] at hN ⊢
  exact schmidt_beck_capDiscrepancy_lower_bound hP_sub hN

/-! ### Main Erdős Problem #988 (`JSP-000821`) Unboundedness Theorems -/

lemma exists_nat_threshold_rpow_quarter (M : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → M < (1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
  have htend :
      Tendsto (fun N : ℕ => (1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 12)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₁, hN₁⟩ := (Filter.tendsto_atTop_atTop.mp htend) (M + 1)
  refine ⟨max 1 N₁, le_max_left 1 N₁, fun N hN => ?_⟩
  have hge := hN₁ N ((le_max_right 1 N₁).trans hN)
  linarith

/-- Extremal spherical-cap discrepancy diverges to `+∞` as `N → ∞`:
`lim_{N → ∞} min_{|P| = N, P ⊆ S²} D(P) = +∞`. -/
theorem tendsto_minCapDiscrepancy_atTop :
    Tendsto minCapDiscrepancy atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := exists_nat_threshold_rpow_quarter b
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 : 1 ≤ N := hN₀_pos.trans hN
  exact (hN₀ N hN).le.trans (schmidt_beck_minCapDiscrepancy_lower_bound h1)

/-- **Erdős Problem #988 (`JSP-000821`) — Closed Spherical Caps (Intrinsic Surface Measure)**:
For every real threshold `M`, there exists `N₀` such that every finite subset `P ⊆ S²` with
`|P| ≥ N₀` admits a closed spherical cap `C(c, t)` (`c ∈ S²`, `t ∈ [-1, 1]`) whose discrepancy
`|#(P ∩ C(c, t)) - |P| · μ̃(C(c, t))|` exceeds `M`. -/
theorem erdos_988 :
    ∀ M : ℝ, ∃ N₀ : ℕ, ∀ P : Finset E3, (P : Set E3) ⊆ S2 → N₀ ≤ P.card →
      ∃ c ∈ S2, ∃ t ∈ Set.Icc (-1 : ℝ) 1, M < capDiscrepancyAt P c t := by
  intro M
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := exists_nat_threshold_rpow_quarter M
  refine ⟨N₀, fun P hP hcard => ?_⟩
  obtain ⟨c, hc, t, ht, hbound⟩ := schmidt_beck_witness_closed hP (hN₀_pos.trans hcard)
  exact ⟨c, hc, t, ht, (hN₀ P.card hcard).trans_le hbound⟩

/-- **Erdős Problem #988 (`JSP-000821`) — Open Spherical Caps (Intrinsic Surface Measure)**:
Unboundedness holds identically for open spherical caps `C°(c, t) = {x ∈ S² : t < ⟪x, c⟫}`. -/
theorem erdos_988_openCap :
    ∀ M : ℝ, ∃ N₀ : ℕ, ∀ P : Finset E3, (P : Set E3) ⊆ S2 → N₀ ≤ P.card →
      ∃ c ∈ S2, ∃ t ∈ Set.Icc (-1 : ℝ) 1, M < openCapDiscrepancyAt P c t := by
  intro M
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := exists_nat_threshold_rpow_quarter M
  refine ⟨N₀, fun P hP hcard => ?_⟩
  obtain ⟨c, hc, t, ht, hbound⟩ := schmidt_beck_witness_open hP (hN₀_pos.trans hcard)
  exact ⟨c, hc, t, ht, (hN₀ P.card hcard).trans_le hbound⟩

/-- **Erdős Problem #988 (`JSP-000821`) — Explicit `(1 - t) / 2` Cap-Area Formulation**:
Direct statement without measure-theoretic wrappers, matching the Archimedes cap-area fraction
`(1 - t) / 2`. -/
theorem erdos_988_formula :
    ∀ M : ℝ, ∃ N₀ : ℕ, ∀ P : Finset E3, (P : Set E3) ⊆ S2 → N₀ ≤ P.card →
      ∃ c ∈ S2, ∃ t ∈ Set.Icc (-1 : ℝ) 1,
        M < |(((P : Set E3) ∩ closedCap c t).ncard : ℝ) - (P.card : ℝ) * ((1 - t) / 2)| := by
  intro M
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := exists_nat_threshold_rpow_quarter M
  refine ⟨N₀, fun P hP hcard => ?_⟩
  obtain ⟨c, hc, t, ht, hbound⟩ := schmidt_beck_formula_witness hP (hN₀_pos.trans hcard)
  exact ⟨c, hc, t, ht, (hN₀ P.card hcard).trans_le hbound⟩

/-- **Erdős Problem #988 (`JSP-000821`) — Indexed Point Sequences (Allowing Repeated Points)**:
Unboundedness holds for arbitrary `N`-tuples `x : Fin N → S2`, even with multiplicities. -/
theorem erdos_988_indexed :
    ∀ M : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ x : Fin N → S2,
      ∃ c ∈ S2, ∃ t ∈ Set.Icc (-1 : ℝ) 1,
        M < |(∑ j : Fin N, if t ≤ ⟪(x j : E3), c⟫_ℝ then (1 : ℝ) else 0) -
          (N : ℝ) * surfaceAreaFrac (closedCap c t)| := by
  intro M
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := exists_nat_threshold_rpow_quarter M
  refine ⟨N₀, fun N hN x => ?_⟩
  obtain ⟨z, t, ht, hbound⟩ := exists_witness_unnormDiscClosed (hN₀_pos.trans hN) x
  refine ⟨(z : E3), z.2, t, ht, ?_⟩
  have heq :
      |(∑ j : Fin N, if t ≤ ⟪(x j : E3), (z : E3)⟫_ℝ then (1 : ℝ) else 0) -
          (N : ℝ) * surfaceAreaFrac (closedCap (z : E3) t)| =
        |unnormDiscClosed x z t| := by
    rw [surfaceAreaFrac_closedCap (norm_eq_of_mem_sphere z) t, capAreaFormula_of_mem_Icc ht]
    have hcard : (N : ℝ) * ((1 - t) / 2) = ∑ _j : Fin N, (1 - t) / 2 := by simp
    rw [hcard, ← Finset.sum_sub_distrib]
    rfl
  rw [heq]
  exact (hN₀ N hN).trans_le hbound

/-- Master combined theorem for **JSP-000821 (Erdős Problem #988)**:
1. Qualitative unboundedness of closed-cap discrepancy (`erdos_988`);
2. Qualitative unboundedness of open-cap discrepancy (`erdos_988_openCap`);
3. Extremal divergence `lim_{N → ∞} Δ(N) = +∞` (`tendsto_minCapDiscrepancy_atTop`);
4. Beck's sharp-exponent quantitative lower bound `(1 / 12) · N^(1 / 4) ≤ Δ(N)` for all `N ≥ 1`. -/
theorem jsp_000821 :
    (∀ M : ℝ, ∃ N₀ : ℕ, ∀ P : Finset E3, (P : Set E3) ⊆ S2 → N₀ ≤ P.card →
      ∃ c ∈ S2, ∃ t ∈ Set.Icc (-1 : ℝ) 1, M < capDiscrepancyAt P c t) ∧
    (∀ M : ℝ, ∃ N₀ : ℕ, ∀ P : Finset E3, (P : Set E3) ⊆ S2 → N₀ ≤ P.card →
      ∃ c ∈ S2, ∃ t ∈ Set.Icc (-1 : ℝ) 1, M < openCapDiscrepancyAt P c t) ∧
    Tendsto minCapDiscrepancy atTop atTop ∧
    (∀ N : ℕ, 1 ≤ N → (1 / 12 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ minCapDiscrepancy N) :=
  ⟨erdos_988, erdos_988_openCap, tendsto_minCapDiscrepancy_atTop,
    fun _ hN => schmidt_beck_minCapDiscrepancy_lower_bound hN⟩

end Jsp000821
