/-
Copyright 2026 Yohsuke Takahashi.
SPDX-License-Identifier: Apache-2.0

Statement bridge for the self-check of JSP-000821 (Erdős Problem #988).

This file is not part of the submitted proof. It restates the problem from
Mathlib alone, without using any definition from `Jsp000821`, and then derives
that statement from the submitted theorem `Jsp000821.erdos_988`.

The problem: for a finite set `P` of points on the unit sphere `S²`, let `D(P)` be
the maximum over all spherical caps `C` of `| |C ∩ P| - α_C |P| |`, where `α_C` is
the normalized area of `C`. Is it true that `min_{|P| = n} D(P) → ∞`?
-/
import Jsp000821

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace AuditBridge

/-! ### Independent definitions (Mathlib only) -/

/-- Points of the unit sphere in `ℝ³`. -/
abbrev Pt := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Share of the total surface area of the sphere taken up by `A`. -/
noncomputable def areaShare (A : Set Pt) : ℝ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere A /
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ).toReal

/-- The closed spherical cap with centre `c` and height `t`. -/
def cap (c : Pt) (t : ℝ) : Set Pt :=
  {x | t ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)), (c : EuclideanSpace ℝ (Fin 3))⟫_ℝ}

/-- `| |C ∩ P| - α_C |P| |` for the cap `C` with centre `c` and height `t`. -/
noncomputable def error (P : Finset Pt) (c : Pt) (t : ℝ) : ℝ :=
  |(((P : Set Pt) ∩ cap c t).ncard : ℝ) - (P.card : ℝ) * areaShare (cap c t)|

/-- `D(P)`, as a supremum in the extended reals, so that no boundedness
side condition can hide in the definition. -/
noncomputable def D (P : Finset Pt) : EReal :=
  ⨆ (c : Pt) (t : ℝ) (_ : t ∈ Set.Icc (-1 : ℝ) 1), (error P c t : EReal)

/-- The original question: `min_{|P| = n} D(P)` tends to infinity. -/
def OriginalQuestion : Prop :=
  Tendsto (fun n : ℕ => ⨅ (P : Finset Pt) (_ : P.card = n), D P) atTop (𝓝 ⊤)

/-! ### Derivation from the submitted theorem -/

/-- Threshold form: every large enough point set has a cap with error above `M`. -/
theorem threshold (M : ℝ) : ∃ N₀ : ℕ, ∀ P : Finset Pt, N₀ ≤ P.card →
    ∃ c : Pt, ∃ t ∈ Set.Icc (-1 : ℝ) 1, M < error P c t := by
  obtain ⟨N₀, h⟩ := Jsp000821.erdos_988 M
  refine ⟨N₀, fun P hP => ?_⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset Jsp000821.E3,
      Q = P.map ⟨Subtype.val, Subtype.val_injective⟩ := ⟨_, rfl⟩
  have hcoe : (Q : Set Jsp000821.E3) = Subtype.val '' (P : Set Pt) := by
    rw [hQ]
    exact Finset.coe_map _ _
  have hcard : Q.card = P.card := by
    rw [hQ]
    exact Finset.card_map _
  have hsub : (Q : Set Jsp000821.E3) ⊆ Jsp000821.S2 := by
    rw [hcoe]
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  obtain ⟨c, hc, t, ht, hM⟩ := h Q hsub (hP.trans_eq hcard.symm)
  refine ⟨⟨c, hc⟩, t, ht, ?_⟩
  have hinter : (Q : Set Jsp000821.E3) ∩ Jsp000821.closedCap c t =
      Subtype.val '' ((P : Set Pt) ∩ cap ⟨c, hc⟩ t) := by
    rw [hcoe]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, hy.2⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨x.2, hxt⟩⟩
  have hcount : ((Q : Set Jsp000821.E3) ∩ Jsp000821.closedCap c t).ncard =
      ((P : Set Pt) ∩ cap ⟨c, hc⟩ t).ncard := by
    rw [hinter]
    exact Set.ncard_image_of_injective _ Subtype.val_injective
  have harea : Jsp000821.surfaceAreaFrac (Jsp000821.closedCap c t) =
      areaShare (cap ⟨c, hc⟩ t) := by
    have hset : (Subtype.val : Jsp000821.S2 → Jsp000821.E3) ⁻¹' Jsp000821.closedCap c t =
        cap ⟨c, hc⟩ t := by
      ext x
      exact ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
    unfold Jsp000821.surfaceAreaFrac Jsp000821.sphereProbMeasure areaShare
    rw [hset, Measure.smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
  unfold Jsp000821.capDiscrepancyAt at hM
  rw [hcount, harea, hcard] at hM
  exact hM

/-- The original question, answered from the submitted theorem. -/
theorem original_question : OriginalQuestion := by
  unfold OriginalQuestion
  rw [EReal.tendsto_nhds_top_iff_real]
  intro M
  obtain ⟨N₀, h⟩ := threshold (M + 1)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hlt : (M : EReal) < ((M + 1 : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.2 (lt_add_one M)
  refine hlt.trans_le (le_iInf fun P => le_iInf fun hP => ?_)
  obtain ⟨c, t, ht, hM⟩ := h P (hn.trans_eq hP.symm)
  exact (EReal.coe_le_coe_iff.2 hM.le).trans
    (le_iSup_of_le c (le_iSup_of_le t (le_iSup_of_le ht le_rfl)))

/-- The minimum is over a nonempty family: `n`-point subsets exist for every `n`. -/
theorem exists_card (n : ℕ) : ∃ P : Finset Pt, P.card = n := by
  classical
  obtain ⟨Q, hsub, hcard⟩ := Jsp000821.exists_finset_S2_card n
  refine ⟨Q.attach.map ⟨fun q => (⟨q.1, hsub q.2⟩ : Pt), ?_⟩, ?_⟩
  · intro a b hab
    exact Subtype.ext (congrArg (fun x : Pt => (x : Jsp000821.E3)) hab)
  · rw [Finset.card_map, Finset.card_attach, hcard]

end AuditBridge

#print AuditBridge.OriginalQuestion
#check @AuditBridge.original_question
#print axioms AuditBridge.original_question
#print axioms AuditBridge.exists_card
