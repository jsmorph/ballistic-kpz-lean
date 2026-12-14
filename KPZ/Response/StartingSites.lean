module

public import KPZ.Response.GradientSqueeze
public import KPZ.Response.WalkCosts

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration Fields Equilibrium

def initial (x : Heights) : Heights := fun i => walk i x

def evolved (x : Heights) (ω : Slice) := evolution (initial x) ω

variable {x : Heights} {ω : Slice} {n : ℕ} {u c : ℝ} {i j : ℤ}

theorem evolution_offers (hω : Regular ω) (x : Heights) :
    Offers (initial x) (evolved x ω) (reverse ω) 0 := by
  intro i j k hk
  obtain ⟨B,w,p,he,hs⟩ := score_has_path hk
  have h := path_le_evolution (initial x) hω p
  rwa [he,hs,← sub_zero (initial x j + k)] at h

theorem evolution_offer (hω : Regular ω) (x : Heights) (i : ℤ) :
    ∃ j, IsOffer (initial x) (evolved x ω) (reverse ω) 0 i j := by
  obtain ⟨B,w,p,he⟩ := evolution_attained (initial x) hω i
  obtain ⟨k,hk,hs⟩ := Intervals.score_above ((Reversal.score_threshold (hω.2 i)).mpr
    ⟨B,w,p,rfl,le_rfl⟩)
  refine ⟨_,k,hk,le_antisymm ?_ (evolution_offers hω x _ _ _ hk)⟩
  rw [evolved,he,sub_zero]
  exact add_le_add le_rfl (by exact_mod_cast hs)

theorem GoodSite.start_bound (h : GoodSite n c u i (reverse ω)) (hω : Regular ω)
    (hx : WalkCosts n c u (Response.translate i x)) (hn : 0 < n) (hc : 0 < c)
    (he : IsOffer (initial x) (evolved x ω) (reverse ω) 0 i j) :
    |(j:ℝ)-i| ≤ 4/c*u*spatialWidth n := by
  obtain ⟨k,hk,he⟩ := he
  have h₁ := h.1 j k hk
  have h₂ : initial x i + speed*n - u*beta n ≤ evolved x ω i := by
    rcases h.2 with h₀|⟨l,hl,h₀⟩
    · rw [NNReal.coe_natCast] at h₀
      exact le_trans (by linarith) (evolution_ge (initial x) hω i)
    have h₃ := evolution_offers hω x i i l hl
    rw [NNReal.coe_natCast] at h₀
    linarith
  have h₃ := (le_abs_self _).trans (hx (j-i))
  rw [walk_translate,sub_add_cancel,Int.cast_sub] at h₃
  rw [NNReal.coe_natCast] at h₁
  change initial x j - initial x i ≤ _ at h₃
  have hs : costSlope n c * |(j:ℝ)-i| ≤ 4*u*beta n := by
    unfold costSlope at *
    linarith
  have hw := width_pos_nat hn
  apply le_of_mul_le_mul_left _ (costSlope_pos (by exact_mod_cast hn : (0:ℝ≥0)<n) hc)
  exact hs.trans_eq (by unfold costSlope; field_simp)

theorem GoodSite.score_bound (h : GoodSite n c u i ω) (hn : 0 < n) (hc : 0 < c)
    (hu : 0 < u) (j : ℤ) : score0 i j ω ≤ speed*n + u*beta n := by
  cases he : passageScore i j ω using WithBot.recBotCoe with
  | bot =>
    simp only [score0,he,WithBot.unbotD_bot,Nat.cast_zero]
    have := speed_pos
    have := beta_pos (n:ℝ≥0)
    positivity
  | coe k =>
    rw [score0_eq he]
    have h₁ := h.1 j k he
    rw [NNReal.coe_natCast] at h₁
    exact (le_add_of_nonneg_right (mul_nonneg
      (costSlope_pos (by exact_mod_cast hn : (0:ℝ≥0)<n) hc).le (abs_nonneg _))).trans h₁

theorem walkCosts_zero (hn : 0 < n) (hc : 0 < c) (hu : 0 < u) (i : ℤ) :
    WalkCosts n c u (translate i 0) := by
  intro j
  simp only [walk,translate,Pi.zero_apply,Finset.sum_const_zero,sub_zero,abs_zero]
  have := beta_pos (n:ℝ≥0)
  have := costSlope_pos (by exact_mod_cast hn : (0:ℝ≥0)<n) (by positivity : 0 < c/4)
  positivity

end Response

end
end KPZ
