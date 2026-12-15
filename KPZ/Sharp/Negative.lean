module

public import KPZ.Sharp.Clip

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower

def debt (c : Setup) (ω : Inputs) :=
  variationExpense c.Λ c.r (c.label true) (c.base (tile 0 0))
    (c.label true) (c.base (tile (0+1) 0)) 10 ω / c.β

theorem debt_nonneg (c : Setup) (ω : Inputs) : 0 ≤ debt c ω :=
  div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _) c.positive.le

theorem debt_small (c : Setup) : Small c.Λ (debt c) 2000000000 := by
  have hd : c.base (tile (0+1) 0) ∈ box c.f (c.base (tile 0 0)) 1 := by
    rw [c.base_near]; decide
  have he : (c.label true).road.mean c.Λ ≤ c.β := c.mean
  apply ((variationExpense_small c.valid c.scale hd c.mean he he 10).div c.positive).mono
  rw [card_marks,div_le_iff₀ c.positive]
  norm_num
  linarith only [c.positive]

variable {g : Grid} {c : Setup} {A B : ℝ}

theorem debt_lower (hg : FrameAt g c) (ha : 0 ≤ A) (B : ℝ) :
    ∀ᵐ ω ∂inputs c.Λ, ∀ u : Fin g.rows, -debt c ω ≤ edge g c 0 u A B ω := by
  filter_upwards [c.balance_le,variation_window c.valid c.layers c.r (c.label true)
    (c.base (tile 0 0)) (c.label true) (c.base (tile (0+1) 0)) 10] with ω hb hv
  intro u
  apply le_csInf (offers_nonempty _ _ _ _ _ _ _)
  rintro x (rfl|⟨a,b,q,p,h,rfl⟩)
  · exact (neg_nonpos.mpr (debt_nonneg c ω)).trans ha
  have ht := hv a b h.1 h.2.1
    (c.window_of_row (h.row_bound hg List.mem_cons_self (by decide) (by decide)))
    (c.window_of_row (h.row_bound hg h.last (by decide) (by decide)))
  have he := div_le_div_of_nonneg_right ((le_abs_self _).trans ht) c.positive.le
  apply le_trans _ ((hb _ _ _ _ h.2.2.1).trans (le_max_right _ _))
  simp only [Setup.balance,labelAt,Setup.value,debt] at *
  rw [sub_div,sub_div,sub_div] at he
  linarith only [he]

def positiveEdge (g : Grid) (c : Setup) (i k : ℤ) (A B : ℝ) (ω : Inputs) :=
  max 0 (edge g c i k A B ω)

theorem positiveEdge_regular (ha : 0 ≤ A) (hb : 0 ≤ B) (g : Grid) (c : Setup) (i k : ℤ) :
    Regular c.Λ (positiveEdge g c i k A B) :=
  ⟨measurable_const.max (edge_measurable _ _ _ _ _ _),
    (integrable_const _).sup (edge_integrable ha hb _ _ _ _)⟩

theorem positiveEdge_sum (hg : FrameAt g c) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hm : mean g c A B ≤ 1) :
    ∑ u : Fin g.rows, ∫ ω, positiveEdge g c 0 u A B ω ∂inputs c.Λ ≤
      g.rows*(2000000001:ℝ) := by
  have hd := debt_small c
  have hx : ∫ ω, debt c ω ∂inputs c.Λ ≤ 2000000000 :=
    (integral_mono hd.int hd.int.abs (fun _ => le_abs_self _)).trans hd.bound
  have he (u : Fin g.rows) :
      ∫ ω, positiveEdge g c 0 u A B ω ∂inputs c.Λ ≤
        (∫ ω, edge g c 0 u A B ω ∂inputs c.Λ)+2000000000 := by
    apply le_trans _ (add_le_add le_rfl hx)
    rw [← integral_add (edge_integrable ha hb g c 0 u) hd.int]
    apply integral_mono_ae (positiveEdge_regular ha hb _ _ _ _).int
      ((edge_integrable ha hb g c 0 u).add hd.int)
    filter_upwards [debt_lower hg ha B] with ω hω
    rw [Pi.add_apply]
    exact max_le (by linarith only [hω u]) (le_add_of_nonneg_right (debt_nonneg c _))
  apply (Finset.sum_le_sum (fun i _ => he i)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mean,div_le_iff₀ (Nat.cast_pos.mpr g.rows_pos)] at hm
  linarith only [hm]

theorem positiveEdge_small (hg : FrameAt g c) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hm : mean g c A B ≤ 1) (i k : ℤ) :
    Small c.Λ (positiveEdge g c i k A B) (g.rows*2000000001) := by
  let u := phase g i k
  refine ⟨positiveEdge_regular ha hb _ _ _ _,?_⟩
  have he (ω : Inputs) : |positiveEdge g c i k A B ω| =
      positiveEdge g c 0 u A B (shift (c.base (tile i (turns g i k))) ω) := by
    rw [positiveEdge,abs_of_nonneg (le_max_left (0:ℝ) _),edge_phase g c i k]
    rfl
  simp_rw [he]
  rw [shifted_integral (positiveEdge_regular ha hb g c 0 u).meas]
  exact (Finset.single_le_sum (f := fun j : Fin g.rows =>
    ∫ ω, positiveEdge g c 0 j A B ω ∂inputs c.Λ)
    (fun _ _ => integral_nonneg fun _ => le_max_left _ _) (Finset.mem_univ u)).trans
    (positiveEdge_sum hg ha hb hm)

end
end KPZ.Sharp
