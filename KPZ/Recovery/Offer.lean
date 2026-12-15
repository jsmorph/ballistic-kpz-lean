module

public import KPZ.Recovery.Backup

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Topology Penalty Road Local Junction Hull
open scoped Classical
noncomputable section

variable {U : Ultrafilter ℕ} {C : ℕ → Setup} {J P T : ℕ}
  {κ K D h L ε η u : ℝ} {c : Setup} {ω : Inputs}

open Tests Realize

variable {j : ℤ} {ν ξ δ : ℝ} {w : List Point}

def Offer (c : Setup) (P T : ℕ) (j : ℤ) (S : Set Vertex) (a : ℝ) :=
  ∃ X, Regular c.Λ X ∧ (∫ ω, X ω ∂inputs c.Λ) ≤ a*T ∧ ∀ ω,
    accepts c P T j (X ω) S (paths (cheapest c P T j S ω)) ω

theorem offer_of_rare (ht : 0 < T) (hD : 0 ≤ D) (hx : 0 < ξ) (hL : 0 < L)
    (hδ : backupCost P ≤ ξ*L) (hw : Plan J 0 (finish T j) w)
    (ha : ∀ ω, accepts c P T j (c.chargeList P w ω) (strip c u 0 (ξ*T))
      (paths (cheapest c P T j (strip c u 0 (ξ*T)) ω)) ω)
    (hp : (inputs c.Λ).real {ω | ¬ Reaches c P T u D ξ j ω} ≤ ξ/L) :
    Offer c P T j (strip c u 0 (ξ*T)) (D+3*ξ) := by
  have hm : MeasurableSet {ω | ¬ Reaches c P T u D ξ j ω} :=
    measurableSet_setOfPred.mpr (measurable_travel _ _ _ _ _ _).not
  obtain ⟨hi,he⟩ := pay_expected (a := D+ξ) hm hw ht hL hδ hp
  refine ⟨_,hi,he.trans_eq (by ring),fun ω => ⟨(ha ω).1,?_⟩⟩
  apply pay_covers ht (by positivity) hL (ha ω).2
  intro h
  exact (cheapest_spec (show Reaches c P T u D ξ j ω from by_contra h)).2

theorem offer {F : Filter ℕ} [F.NeBot] (hs : Spacing J P) (hν : ν ≤ 1)
    (hv : 100002 ≤ (1-ν)*J) (hu : |u| < ν) (hξ : 0 < ξ)
    (h : (u,D) ∈ attainable F C P) :
    ∃ δ > (0:ℝ), ∀ᶠ T : ℕ in atTop, ∀ᶠ n in F, ∀ j : ℤ, |(j:ℝ)-u*T| ≤ δ*T →
      Offer (C n) P T j (strip (C n) u 0 (ξ*T)) (D+3*ξ) := by
  have hi : Interior F C P u :=
    ⟨_,road_nonneg F C hs hv ((abs_nonneg u).trans hu.le) le_rfl,hu⟩
  let L := backupCost P/ξ
  have hL := div_pos (backup_pos P) hξ
  obtain ⟨d,hd,hf⟩ := fallback hs hν hv hu hξ
  obtain ⟨e,he,hr⟩ := realize hs h hi hξ (div_pos hξ hL)
  refine ⟨min d e,lt_min hd he,?_⟩
  filter_upwards [hf,hr,eventually_gt_atTop 0] with T h₁ h₂ ht
  filter_upwards [h₂] with n hn j hj
  have hh := fun {x : ℝ} (h : min d e ≤ x) =>
    hj.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  obtain ⟨w,hw,ha⟩ := h₁ j (hh (min_le_left _ _)) (C n)
  exact offer_of_rare ht (Hull.nonneg h) hξ hL (mul_div_cancel₀ _ hξ.ne').ge hw ha
    (hn j (hh (min_le_right _ _)))

end
end KPZ.Recovery
