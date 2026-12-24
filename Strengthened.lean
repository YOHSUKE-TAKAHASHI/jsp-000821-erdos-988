/-
Copyright 2026 Yohsuke Takahashi.
SPDX-License-Identifier: Apache-2.0

Supplement to `Jsp000821.lean` for JSP-000821 (Erdős Problem #988): a better
constant in the quantitative lower bound, `|P| ≤ 114 · D(P)^4`.
Developed with OpenAI dot assistance. See `ATTRIBUTION.md`.
-/
import Jsp000821

open MeasureTheory Measure Metric Set Filter intervalIntegral
open scoped Real InnerProductSpace Topology ENNReal NNReal Pointwise
namespace Jsp000821
namespace Strengthened

noncomputable def avg {N : ℕ} (u : Fin N → Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)^2) * ∑ j, ∑ k, u j k

lemma avg_const {N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    avg (fun (_ _ : Fin N) => c) = c := by
  have hp : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp [avg, nsmul_eq_mul]
  field_simp

lemma avg_sub {N : ℕ} (u v : Fin N → Fin N → ℝ) :
    avg (fun j k => u j k - v j k) = avg u - avg v := by
  simp only [avg, Finset.sum_sub_distrib, mul_sub]

lemma avg_mul {N : ℕ} (c : ℝ) (u : Fin N → Fin N → ℝ) :
    avg (fun j k => c * u j k) = c * avg u := by
  unfold avg
  simp_rw [← Finset.mul_sum]
  ring

lemma avg_sum {N : ℕ} {ι : Type*} (s : Finset ι) (u : ι → Fin N → Fin N → ℝ) :
    avg (fun j k => ∑ i ∈ s, u i j k) = ∑ i ∈ s, avg (u i) := by
  unfold avg
  rw [← Finset.mul_sum]
  congr 1
  calc
    (∑ j : Fin N, ∑ k : Fin N, ∑ i ∈ s, u i j k) =
        ∑ j : Fin N, ∑ i ∈ s, ∑ k : Fin N, u i j k := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

lemma avg_mono {N : ℕ} (u v : Fin N → Fin N → ℝ)
    (h : ∀ j k, u j k ≤ v j k) : avg u ≤ avg v := by
  unfold avg
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => h j k)
    (by positivity)

lemma shifted_zonal (m : ℕ) :
    (1 / 2 : ℝ) * (∫ s in (-1 : ℝ)..1, ((1 + s) / 2) ^ m) = 1 / ((m : ℝ) + 1) := by
  have heq : (fun s : ℝ => ((1 + s) / 2) ^ m) = fun s : ℝ => ((1 + s) ^ m) / 2 ^ m := by
    ext s
    rw [div_pow]
  rw [heq, intervalIntegral.integral_div]
  have ht : (∫ s in (-1 : ℝ)..1, (1 + s) ^ m) = ∫ s in (0 : ℝ)..2, s ^ m := by
    have ht0 := (intervalIntegral.integral_comp_add_right (fun s : ℝ => s ^ m) 1 :
      (∫ s in (-1 : ℝ)..1, (s + 1) ^ m) = ∫ s in (-1 + 1 : ℝ)..(1 + 1), s ^ m)
    rw [show (-1:ℝ)+1=0 by norm_num, show (1:ℝ)+1=2 by norm_num] at ht0
    simpa only [add_comm] using ht0
  rw [ht, integral_pow]
  have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, pow_succ]
  field_simp

lemma shifted_moment {N : ℕ} (_hN : 1 ≤ N) (u : Fin N → Fin N → ℝ)
    (hm : ∀ m : ℕ, (if Even m then 1 / ((m : ℝ) + 1) else 0) ≤
      avg (fun j k => (u j k)^m)) (m : ℕ) :
    1 / ((m : ℝ) + 1) ≤ avg (fun j k => ((1 + u j k)/2)^m) := by
  have hexp (s : ℝ) : ((1 + s)/2)^m =
      ∑ i ∈ Finset.range (m+1), ((m.choose i : ℝ) / 2^m) * s^i := by
    rw [div_pow, add_comm, add_pow, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [one_pow, mul_one]
    ring
  have hInt : (1/2 : ℝ) * (∫ s in (-1 : ℝ)..1, ((1+s)/2)^m) =
      ∑ i ∈ Finset.range (m+1), ((m.choose i : ℝ) / 2^m) *
        (if Even i then 1 / ((i : ℝ)+1) else 0) := by
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul, ← integral_pow_symm i]
      ring
    · intro i _
      exact ((continuous_const.mul (continuous_pow i)).intervalIntegrable _ _)
  rw [shifted_zonal] at hInt
  rw [hInt]
  have hAvg : avg (fun j k => ((1+u j k)/2)^m) =
      ∑ i ∈ Finset.range (m+1), ((m.choose i : ℝ) / 2^m) * avg (fun j k => (u j k)^i) := by
    simp_rw [hexp]
    rw [avg_sum]
    exact Finset.sum_congr rfl fun i _ => avg_mul _ _
  rw [hAvg]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (by positivity)

/-- Exact weighted tail: the error in the weighted partial sum is one third
of the unweighted Wallis tail divided by K+1. -/
lemma weighted_tail (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m / ((m : ℝ)+1) =
      1/3 - binomTail K / (3*((K : ℝ)+1)) := by
  induction K with
  | zero => norm_num [binomTail_zero]
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k+1) = insert (k+1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih, binomTail_succ]
    have hcoeff := binomTail_eq k
    push_cast
    have hk : (k : ℝ)+1 ≠ 0 := by positivity
    have hk2 : (k : ℝ)+2 ≠ 0 := by positivity
    rw [hcoeff]
    field_simp
    ring

lemma unweighted_partial (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m = 1 - binomTail K := by
  unfold binomTail; ring

lemma diag_avg {N : ℕ} (hN : 1 ≤ N) (v : Fin N → Fin N → ℝ)
    (hv : ∀ j k, 0 ≤ v j k) (hd : ∀ j, v j j = 1) (m : ℕ) :
    1 / (N : ℝ) ≤ avg (fun j k => v j k ^ m) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : (N : ℝ) ≤ ∑ j : Fin N, ∑ k : Fin N, v j k ^ m := by
    calc
      (N : ℝ) = ∑ _j : Fin N, (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        have hh := Finset.single_le_sum (f := fun k : Fin N => v j k ^ m)
          (fun k _ => pow_nonneg (hv j k) m) (Finset.mem_univ j)
        simpa [hd j] using hh
  unfold avg
  calc
    1 / (N : ℝ) = (1 / (N : ℝ)^2) * N := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

lemma sum_shifted_approx {N : ℕ} (hN : 1 ≤ N) (v : Fin N → Fin N → ℝ) (K : ℕ) :
    avg (fun j k => approxSqrtPoly K (v j k)) =
      1 - ∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m * avg (fun j k => v j k ^ m) := by
  simp only [approxSqrtPoly]
  rw [avg_sub, avg_const hN, avg_sum]
  congr 1
  exact Finset.sum_congr rfl fun m _ => avg_mul _ _

lemma shifted_deficit {N : ℕ} (hN : 1 ≤ N) (v : Fin N → Fin N → ℝ)
    (hv : ∀ j k, v j k ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ j, v j j = 1)
    (hm : ∀ m : ℕ, 1 / ((m : ℝ)+1) ≤ avg (fun j k => v j k ^ m)) :
    (2/3 : ℝ) * binomTail (N-1) / N ≤
      2/3 - avg (fun j k => Real.sqrt (1-v j k)) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  let G : ℕ → ℝ := fun m => binomHalfCoeff m *
    (avg (fun j k => v j k ^ m) - 1 / ((m : ℝ)+1))
  have hG (m : ℕ) : 0 ≤ G m := mul_nonneg (binomHalfCoeff_nonneg _) (sub_nonneg.mpr (hm m))
  have hfinite (K : ℕ) (hK : N ≤ K) :
      ∑ m ∈ Finset.Icc N K, binomHalfCoeff m * (1/(N:ℝ) - 1/((m:ℝ)+1)) ≤
        ∑ m ∈ Finset.Icc 1 K, G m := by
    calc
      _ ≤ ∑ m ∈ Finset.Icc N K, G m := by
        apply Finset.sum_le_sum
        intro m _
        exact mul_le_mul_of_nonneg_left
          (sub_le_sub_right (diag_avg hN v (fun j k => (hv j k).1) hd m) _)
          (binomHalfCoeff_nonneg _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun m h => by simp only [Finset.mem_Icc] at h ⊢; omega)
        (fun m _ _ => hG m)
  have htail (K : ℕ) (hK : N ≤ K) :
      ∑ m ∈ Finset.Icc N K, binomHalfCoeff m * (1/(N:ℝ) - 1/((m:ℝ)+1)) =
        (2/3 : ℝ) * binomTail (N-1)/N - binomTail K/N +
          binomTail K/(3*((K:ℝ)+1)) := by
    have hj : Disjoint (Finset.Icc 1 (N-1)) (Finset.Icc N K) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_Icc] at ha hb
      omega
    have hu : Finset.Icc 1 (N-1) ∪ Finset.Icc N K = Finset.Icc 1 K := by
      ext a; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have h1 := unweighted_partial K
    rw [← hu, Finset.sum_union hj, unweighted_partial] at h1
    have h2 := weighted_tail K
    rw [← hu, Finset.sum_union hj, weighted_tail] at h2
    have hcast : ((N-1 : ℕ) : ℝ)+1 = N := by
      rw [Nat.cast_sub hN]; norm_num
    rw [hcast] at h2
    have hterm :
        (∑ m ∈ Finset.Icc N K, binomHalfCoeff m * (1/(N:ℝ) - 1/((m:ℝ)+1))) =
          (1/(N:ℝ)) * (∑ m ∈ Finset.Icc N K, binomHalfCoeff m) -
            ∑ m ∈ Finset.Icc N K, binomHalfCoeff m / ((m:ℝ)+1) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one_div]
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [hterm]
    have hdiff : (∑ m ∈ Finset.Icc N K, binomHalfCoeff m) =
        binomTail (N-1) - binomTail K := by linarith
    rw [hdiff]
    have hw : (∑ m ∈ Finset.Icc N K, binomHalfCoeff m / ((m:ℝ)+1)) =
        binomTail (N-1)/(3*(N:ℝ)) - binomTail K/(3*((K:ℝ)+1)) := by linarith
    rw [hw]
    ring
  have hbound (r : ℕ) :
      (2/3 : ℝ) * binomTail (N-1)/N - binomTail (2*(N+r)-1)/N ≤
        2/3 - avg (fun j k => Real.sqrt (1-v j k)) := by
    let K := 2*(N+r)-1
    have hK : N ≤ K := by dsimp [K]; omega
    have hpoint : avg (fun j k => Real.sqrt (1-v j k)) ≤
        avg (fun j k => approxSqrtPoly K (v j k)) := by
      apply avg_mono
      intro j k
      exact sqrt_le_approxSqrtPoly_odd (show 1 ≤ N+r by omega)
        ⟨by linarith [(hv j k).1], (hv j k).2⟩
    rw [sum_shifted_approx hN] at hpoint
    have hexp : ∑ m ∈ Finset.Icc 1 K, G m =
      (∑ m ∈ Finset.Icc 1 K, binomHalfCoeff m * avg (fun j k => v j k ^ m)) -
        (1/3 - binomTail K/(3*((K:ℝ)+1))) := by
      simp only [G, mul_sub, Finset.sum_sub_distrib, mul_one_div, weighted_tail]
    have hfin := hfinite K hK
    rw [htail K hK, hexp] at hfin
    dsimp [K] at hfin hpoint ⊢
    linarith
  have htail0 : Tendsto binomTail atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (binomTail_pos n).le) binomTail_le_inv_sqrt
    have h : Tendsto (fun n : ℕ => (2 : ℝ) * n + 1) atTop atTop :=
      by
        rw [Filter.tendsto_atTop]
        intro b
        obtain ⟨n, hn⟩ := exists_nat_gt b
        filter_upwards [eventually_ge_atTop n] with r hr
        have hcast : (n:ℝ) ≤ r := by exact_mod_cast hr
        linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
    simpa only [Function.comp_def, one_div] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h))
  have hk : Tendsto (fun r : ℕ => 2*(N+r)-1) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop b] with r hr
    omega
  have hc := (htail0.comp hk).div_const (N:ℝ)
  have ht : Tendsto (fun r : ℕ => (2/3:ℝ)*binomTail (N-1)/N - binomTail (2*(N+r)-1)/N)
      atTop (𝓝 ((2/3:ℝ)*binomTail (N-1)/N)) := by
    simpa using tendsto_const_nhds.sub hc
  exact le_of_tendsto' ht hbound



/-- Uniform finite-configuration L² improvement, in the original normalization. -/
theorem improved_l2_exact {N : ℕ} (hN : 1 ≤ N) (x : Fin N → S2) :
    (N:ℝ)*binomTail (N-1)/3 ≤
      ∫ z : S2, (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t)^2) ∂sphereProbMeasure := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  let u : Fin N → Fin N → ℝ := fun j k => ⟪(x j : E3), (x k : E3)⟫_ℝ
  let v : Fin N → Fin N → ℝ := fun j k => (1+u j k)/2
  have hmem : ∀ j k, v j k ∈ Set.Icc (0 : ℝ) 1 := by
    intro j k
    have h := inner_mem_Icc_of_S2 (x j) (x k)
    change 0 ≤ (1+u j k)/2 ∧ (1+u j k)/2 ≤ 1
    exact ⟨by dsimp [u]; linarith [h.1], by dsimp [u]; linarith [h.2]⟩
  have hdiag : ∀ j, v j j = 1 := by
    intro j
    dsimp [v,u]
    rw [inner_self_of_S2]
    norm_num
  have hm : ∀ m : ℕ, 1 / ((m : ℝ)+1) ≤ avg (fun j k => v j k ^ m) := by
    intro m
    exact shifted_moment hN u (fun i => welch_moment_excess hN x i) m
  have hdef := shifted_deficit hN v hmem hdiag hm
  have hnorm : ∀ j k, ‖(x j : E3) - (x k : E3)‖ = 2 * Real.sqrt (1-v j k) := by
    intro j k
    rw [norm_sub_eq_sqrt_two_mul_of_S2]
    have heq : 1-u j k = 2*(1-v j k) := by dsimp [v]; ring
    change Real.sqrt 2 * Real.sqrt (1-u j k) = _
    rw [heq, Real.sqrt_mul zero_le_two, ← mul_assoc, Real.mul_self_sqrt zero_le_two]
  rw [stolarsky_invariance_unnormClosed]
  simp_rw [hnorm, ← Finset.mul_sum]
  have hscale := mul_le_mul_of_nonneg_left hdef (show (0:ℝ) ≤ (N:ℝ)^2/2 by positivity)
  unfold avg at hscale
  have hscale' : (N:ℝ) * binomTail (N-1)/3 ≤
      (1/4:ℝ)*((4/3:ℝ)*(N:ℝ)^2 -
        2*(∑ j : Fin N, ∑ k : Fin N, Real.sqrt (1-v j k))) := by
    field_simp [hp.ne'] at hscale ⊢
    nlinarith
  exact hscale'

/-- Uniform finite-configuration L² improvement, in the original normalization. -/
theorem improved_l2 {N : ℕ} (hN : 1 ≤ N) (x : Fin N → S2) :
    Real.sqrt (N : ℝ) / 6 ≤
      ∫ z : S2, (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t)^2) ∂sphereProbMeasure := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.2 hp
  have hb : 1/(2*Real.sqrt (N:ℝ)) ≤ binomTail (N-1) := by
    by_cases h : N=1
    · subst N; norm_num [binomTail_zero]
    · have hNm : 1 ≤ N-1 := by omega
      have hle : Real.sqrt ((N-1:ℕ):ℝ) ≤ Real.sqrt (N:ℝ) := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast Nat.sub_le N 1
      have hpos : 0 < Real.sqrt ((N-1:ℕ):ℝ) := by positivity
      exact (one_div_le_one_div_of_le (by positivity : 0 < 2*Real.sqrt ((N-1:ℕ):ℝ))
        (by linarith : 2*Real.sqrt ((N-1:ℕ):ℝ) ≤ 2*Real.sqrt (N:ℝ))).trans
          (inv_two_sqrt_le_binomTail hNm)
  have hmul := mul_le_mul_of_nonneg_left hb hp.le
  have heq : (N:ℝ)*(1/(2*Real.sqrt (N:ℝ))) = Real.sqrt (N:ℝ)/2 := by
    field_simp [hs.ne']
    nlinarith [Real.sq_sqrt hp.le]
  rw [heq] at hmul
  linarith [improved_l2_exact hN x]

/-- Same bound for a generic pointwise uniform absolute-error upper bound. -/
lemma improved_bound_of_uniform {N : ℕ} (hN : 1 ≤ N) (x : Fin N → S2) (B : ℝ)
    (_hB : 0 ≤ B) (h : ∀ z : S2, ∀ t ∈ Set.Icc (-1:ℝ) 1, |unnormDiscClosed x z t| ≤ B) :
    Real.sqrt (N:ℝ) ≤ 12*B^2 := by
  have h1d : ∀ z : S2, (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t)^2) ≤ 2*B^2 := by
    intro z
    have hmono : (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t)^2) ≤
        ∫ _ in (-1:ℝ)..1, B^2 := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_unnormDiscClosed_sq x z) intervalIntegrable_const fun t ht => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h z t ht) 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hInt : Integrable (fun z : S2 => ∫ t in (-1 : ℝ)..1,
      (unnormDiscClosed x z t)^2) sphereProbMeasure := by
    apply integrable_of_continuous_S2
    simp_rw [integral_t_unnormDiscClosed_sq]
    fun_prop
  have h2 := integral_mono hInt (integrable_const (2*B^2)) h1d
  have hconst : (∫ _z : S2, (2*B^2) ∂sphereProbMeasure) = 2*B^2 := by simp
  rw [hconst] at h2
  linarith [improved_l2 hN x]

/-- Same bound for a generic pointwise uniform absolute-error upper bound. -/
lemma improved_bound_of_uniform_exact {N : ℕ} (hN : 1 ≤ N) (x : Fin N → S2) (B : ℝ)
    (_hB : 0 ≤ B) (h : ∀ z : S2, ∀ t ∈ Set.Icc (-1:ℝ) 1, |unnormDiscClosed x z t| ≤ B) :
    (N:ℝ)*binomTail (N-1) ≤ 6*B^2 := by
  have h1d : ∀ z : S2, (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t)^2) ≤ 2*B^2 := by
    intro z
    have hmono : (∫ t in (-1 : ℝ)..1, (unnormDiscClosed x z t)^2) ≤
        ∫ _ in (-1:ℝ)..1, B^2 := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_unnormDiscClosed_sq x z) intervalIntegrable_const fun t ht => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h z t ht) 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hInt : Integrable (fun z : S2 => ∫ t in (-1 : ℝ)..1,
      (unnormDiscClosed x z t)^2) sphereProbMeasure := by
    apply integrable_of_continuous_S2
    simp_rw [integral_t_unnormDiscClosed_sq]
    fun_prop
  have h2 := integral_mono hInt (integrable_const (2*B^2)) h1d
  have hconst : (∫ _z : S2, (2*B^2) ∂sphereProbMeasure) = 2*B^2 := by simp
  rw [hconst] at h2
  linarith [improved_l2_exact hN x]

/-- Explicit algebraic strength: N ≤ 144 D(P)^4, improving the prior
public formalization's constant 512. -/
theorem card_le_144_mul_discrepancy_pow_four {P : Finset E3}
    (hP : (P : Set E3) ⊆ S2) (hcard : 1 ≤ P.card) :
    (P.card:ℝ) ≤ 144 * capDiscrepancy P ^ 4 := by
  let e : Fin P.card ≃ {p // p ∈ P} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let x : Fin P.card → S2 := fun j => ⟨(e j).1, hP (e j).2⟩
  have hbound (z : S2) (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
      |unnormDiscClosed x z t| ≤ capDiscrepancy P := by
    rw [← capDiscrepancyAt_eq_abs_unnormDiscClosed P hP e z ht]
    unfold capDiscrepancy
    exact le_csSup (bddAbove_capDiscrepancySet P) ⟨(z:E3), z.2, t, ht, rfl⟩
  let z : S2 := x ⟨0, by omega⟩
  have hD := (abs_nonneg _).trans (hbound z 0 (by norm_num))
  have hsq := improved_bound_of_uniform hcard x (capDiscrepancy P) hD hbound
  have hsq' := pow_le_pow_left₀ (Real.sqrt_nonneg (P.card:ℝ)) hsq 2
  rw [Real.sq_sqrt (by positivity)] at hsq'
  nlinarith

theorem minCapDiscrepancy_lower_bound {N : ℕ} (hN : 1 ≤ N) :
    (1/Real.sqrt 12 : ℝ) * (N:ℝ)^(1/4:ℝ) ≤ minCapDiscrepancy N := by
  unfold minCapDiscrepancy
  obtain ⟨P₀, hp₀, hc₀⟩ := exists_finset_S2_card N
  refine le_csInf ⟨capDiscrepancy P₀, P₀, hp₀, hc₀, rfl⟩ ?_
  rintro D ⟨P, hP, hc, rfl⟩
  have hcard : 1 ≤ P.card := by omega
  have hpoly := card_le_144_mul_discrepancy_pow_four hP hcard
  rw [hc] at hpoly
  have hD : 0 ≤ capDiscrepancy P := by
    linarith [schmidt_beck_capDiscrepancy_lower_bound hP hcard,
      (show 0 ≤ (1/12:ℝ) * (P.card:ℝ)^(1/4:ℝ) by positivity)]
  have hpow : ((1/Real.sqrt 12:ℝ)*(N:ℝ)^(1/4:ℝ))^4 = (N:ℝ)/144 := by
    rw [mul_pow, div_pow, one_pow, show Real.sqrt 12 ^ 4 = 144 by
        rw [show (4:ℕ)=2*2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num,
      ← Real.rpow_natCast ((N:ℝ)^(1/4:ℝ)) 4, ← Real.rpow_mul (by positivity)]
    norm_num
    ring
  apply (pow_le_pow_iff_left₀ (by positivity) hD (by norm_num : (4:ℕ) ≠ 0)).mp
  rw [hpow]
  linarith


/-- Monotonicity of the lower Wallis estimate. -/
lemma wallis_lower_step (k : ℕ) :
    binomTail k ^ 2 * (k:ℝ) ≤ binomTail (k+1)^2 * ((k:ℝ)+1) := by
  have hrat := binomTail_ratio (K := k+1) (by omega)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hrat
  have h1 : (2*((k:ℝ)+1))^2*binomTail (k+1)^2 =
      (2*((k:ℝ)+1)-1)^2*binomTail k^2 := by
    have := congrArg (fun x : ℝ => x^2) hrat
    linarith
  have h2 : (2*((k:ℝ)+1))^2*(binomTail k^2*(k:ℝ)) ≤
      (2*((k:ℝ)+1))^2*(binomTail (k+1)^2*((k:ℝ)+1)) := by
    nlinarith [sq_nonneg (binomTail k)]
  exact le_of_mul_le_mul_left h2 (by positivity)

lemma wallis_upper_step (k : ℕ) :
    binomTail (k+1)^2 * ((k:ℝ)+2) ≤ binomTail k^2*((k:ℝ)+1) := by
  have hrat := binomTail_ratio (K := k+1) (by omega)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hrat
  have h1 : (2*((k:ℝ)+1))^2*binomTail (k+1)^2 =
      (2*((k:ℝ)+1)-1)^2*binomTail k^2 := by
    have := congrArg (fun x : ℝ => x^2) hrat
    linarith
  have h2 : (2*((k:ℝ)+1))^2*(binomTail (k+1)^2*((k:ℝ)+2)) ≤
      (2*((k:ℝ)+1))^2*(binomTail k^2*((k:ℝ)+1)) := by
    nlinarith [sq_nonneg (binomTail k), (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  exact le_of_mul_le_mul_left h2 (by positivity)

lemma wallis_lower_mono : Monotone (fun k : ℕ => binomTail k^2 * (k:ℝ)) := by
  apply monotone_nat_of_le_succ
  intro k
  simpa using wallis_lower_step k

lemma wallis_upper_antitone : Antitone (fun k : ℕ => binomTail k^2 * ((k:ℝ)+1)) := by
  apply antitone_nat_of_succ_le
  intro k
  change binomTail (k+1)^2 * (((k+1:ℕ):ℝ)+1) ≤ binomTail k^2*((k:ℝ)+1)
  push_cast
  rw [show (k:ℝ)+1+1 = (k:ℝ)+2 by ring]
  exact wallis_upper_step k

/-- Uniform rational Wallis lower estimate, obtained from monotonicity and
one exact rational value at k=32. -/
lemma wallis_six_nineteenths (k : ℕ) :
    (6/19 : ℝ) ≤ binomTail k^2 * ((k:ℝ)+1) := by
  have h32 : (6/19 : ℝ) ≤ binomTail 32 ^ 2 * 32 := by
    rw [binomTail_eq]
    norm_num [binomHalfCoeff]
  by_cases hk : 32 ≤ k
  · have h := wallis_lower_mono hk
    change binomTail 32^2 * (32:ℝ) ≤ binomTail k^2*(k:ℝ) at h
    nlinarith [sq_nonneg (binomTail k)]
  · have h := wallis_upper_antitone (show k ≤ 32 by omega)
    change binomTail 32^2 * ((32:ℝ)+1) ≤ binomTail k^2*((k:ℝ)+1) at h
    nlinarith [sq_nonneg (binomTail 32)]

/-- Sharper rational fourth-power bound, N ≤ 114 D(P)^4. -/
theorem card_le_114_mul_discrepancy_pow_four {P : Finset E3}
    (hP : (P : Set E3) ⊆ S2) (hcard : 1 ≤ P.card) :
    (P.card:ℝ) ≤ 114 * capDiscrepancy P ^ 4 := by
  let e : Fin P.card ≃ {p // p ∈ P} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let x : Fin P.card → S2 := fun j => ⟨(e j).1, hP (e j).2⟩
  have hbound (z : S2) (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
      |unnormDiscClosed x z t| ≤ capDiscrepancy P := by
    rw [← capDiscrepancyAt_eq_abs_unnormDiscClosed P hP e z ht]
    unfold capDiscrepancy
    exact le_csSup (bddAbove_capDiscrepancySet P) ⟨(z:E3), z.2, t, ht, rfl⟩
  let z : S2 := x ⟨0, by omega⟩
  have hD := (abs_nonneg _).trans (hbound z 0 (by norm_num))
  have he := improved_bound_of_uniform_exact hcard x (capDiscrepancy P) hD hbound
  have hw := wallis_six_nineteenths (P.card-1)
  have hc : ((P.card-1:ℕ):ℝ)+1 = P.card := by rw [Nat.cast_sub hcard]; ring
  rw [hc] at hw
  have hsq := pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) (binomTail_pos _).le) he 2
  have hmul := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card)
  nlinarith


/-- Stronger bound on the infimum, precisely equivalent to the fourth-power
formulated inequality for individual nonempty point sets. -/
theorem minCapDiscrepancy_lower_bound_114 {N : ℕ} (hN : 1 ≤ N) :
    ((N:ℝ)/114)^(1/4:ℝ) ≤ minCapDiscrepancy N := by
  unfold minCapDiscrepancy
  obtain ⟨P₀, hp₀, hc₀⟩ := exists_finset_S2_card N
  refine le_csInf ⟨capDiscrepancy P₀, P₀, hp₀, hc₀, rfl⟩ ?_
  rintro D ⟨P, hP, hc, rfl⟩
  have hcard : 1 ≤ P.card := by omega
  have hpoly := card_le_114_mul_discrepancy_pow_four hP hcard
  rw [hc] at hpoly
  have hD : 0 ≤ capDiscrepancy P := by
    linarith [schmidt_beck_capDiscrepancy_lower_bound hP hcard,
      (show 0 ≤ (1/12:ℝ) * (P.card:ℝ)^(1/4:ℝ) by positivity)]
  have hpow : (((N:ℝ)/114)^(1/4:ℝ))^4 = (N:ℝ)/114 := by
    rw [← Real.rpow_natCast (((N:ℝ)/114)^(1/4:ℝ)) 4, ← Real.rpow_mul (by positivity)]
    norm_num
  apply (pow_le_pow_iff_left₀ (by positivity) hD (by norm_num : (4:ℕ) ≠ 0)).mp
  rw [hpow]
  linarith

#print axioms minCapDiscrepancy_lower_bound_114
#print axioms improved_l2_exact
#print axioms card_le_114_mul_discrepancy_pow_four
#print axioms improved_l2
#print axioms card_le_144_mul_discrepancy_pow_four
#print axioms minCapDiscrepancy_lower_bound
end Strengthened
end Jsp000821
