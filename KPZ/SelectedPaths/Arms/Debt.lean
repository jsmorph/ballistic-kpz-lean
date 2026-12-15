module

public import KPZ.SelectedPaths.Arms.Pair

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower Sharp

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω η : Inputs} {g : Grid}
  {i j k t : ℤ} {u v w : Vertex} {q A B h ζ δ ε : ℝ}
  {d e : Wall g} {p : List Vertex}
  {a b : End g}

def End.fee (a : End g) (c : Setup) (i : ℤ) (ω : Inputs) :=
  expense c.Λ c.r (c.label true) (a.wall.foot c i 0) 4 (a.supply ω) / c.β

theorem End.fee_small (a : End g) (c : Setup) (i : ℤ) : Small c.Λ (a.fee c i) 2000000 := by
  apply (((expense_small c.valid c.scale c.mean
    (show (c.label true).road.mean c.Λ ≤ c.β from c.mean)
    (a.wall.foot c i 0) 4).comp (a.law c.Λ)).div c.positive).mono
  rw [card_marks,div_le_iff₀ c.positive]
  norm_num
  linarith only [c.positive]

theorem End.fee_nonneg (a : End g) (c : Setup) (i : ℤ) (ω : Inputs) :
    0 ≤ a.fee c i ω := div_nonneg (expense_nonneg _ _ _ _ _ _) c.positive.le

theorem End.error (a : End g) (c : Setup) (i : ℤ) (u : Vertex) (ω : Inputs) :
    |(a.tag c i 0 u ω).value - localValue c.Λ c.r (a.label c) (a.wall.foot c i 0) u ω / c.β| ≤
      a.fee c i ω + a.fee c i ω := by
  rw [a.value,End.tag,Wall.tag]
  simp only [add_div,add_sub_cancel_left]
  split
  · rw [abs_div,abs_of_pos c.positive,End.fee,← add_div]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add (bias_bound _ _ _ _ _ _ _) (bias_bound _ _ _ _ _ _ _))) c.positive.le
  simp only [zero_div,abs_zero]
  exact add_nonneg (a.fee_nonneg _ _ _) (a.fee_nonneg _ _ _)

def difference (c : Setup) (a b : End g) (ω : Inputs) :=
  variationExpense c.Λ c.r (a.label c) (a.wall.foot c 0 0)
    (b.label c) (b.wall.foot c (0+1) 0) 4 ω / c.β

theorem difference_nonneg (c : Setup) (a b : End g) (ω : Inputs) : 0 ≤ difference c a b ω :=
  div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _) c.positive.le

theorem difference_small (hg : FrameAt g c) (a b : End g) :
    Small c.Λ (difference c a b) 200000000 := by
  have hd : b.wall.foot c (0+1) 0 ∈ Local.box c.f (a.wall.foot c 0 0) (4+4) :=
    box_add (box_symm (place_small hg 0 le_rfl zero_le_one a.wall.phase))
      (place_small hg (0+1) (by decide) (by decide) b.wall.phase)
  apply ((variationExpense_small c.valid c.scale hd c.mean (a.mean c) (b.mean c) 4).div
    c.positive).mono
  rw [card_marks,div_le_iff₀ c.positive]
  norm_num
  linarith only [c.positive]

def debt (c : Setup) (a b : End g) :=
  difference c a b + (a.fee c 0 + a.fee c 0) + (b.fee c (0+1) + b.fee c (0+1))

theorem debt_nonneg (c : Setup) (a b : End g) (ω : Inputs) : 0 ≤ debt c a b ω :=
  add_nonneg (add_nonneg (difference_nonneg _ _ _ _)
    (add_nonneg (a.fee_nonneg _ _ _) (a.fee_nonneg _ _ _)))
    (add_nonneg (b.fee_nonneg _ _ _) (b.fee_nonneg _ _ _))

theorem debt_small (hg : FrameAt g c) (a b : End g) : Small c.Λ (debt c a b) 208000000 := by
  apply (((difference_small hg a b).add ((a.fee_small c 0).add (a.fee_small c 0))).add
    ((b.fee_small c (0+1)).add (b.fee_small c (0+1)))).mono
  norm_num

theorem quote_bound (hg : FrameAt g c) (a b : End g) :
    ∀ᵐ ω ∂inputs c.Λ, ∀ q ∈ quotes c 0 0 a.wall b.wall (a.supply ω) (b.supply ω),
      -debt c a b ω ≤ q := by
  filter_upwards [c.balance_le,variation_window c.valid c.layers c.r (a.label c)
    (a.wall.foot c 0 0) (b.label c) (b.wall.foot c (0+1) 0) 4] with ω hb hv q hq
  obtain ⟨u,v,p,h⟩ := hq
  have hu := h.1.in_window hg (h.2.2.2 _ List.mem_cons_self)
  have hv' := h.2.1.in_window hg (h.2.2.2 _ h.last)
  have hc := hv u v (by rw [a.site]; exact h.1) (by rw [b.site]; exact h.2.1) hu hv'
  have hd := div_le_div_of_nonneg_right ((le_abs_self _).trans hc) c.positive.le
  rw [sub_div,sub_div,sub_div] at hd
  have hf : c.Follows ω (a.tag c 0 0 u ω) (b.tag c (0+1) 0 v ω) q p := by
    have hh := h.2.2.1
    rw [Setup.Follows,a.bits] at hh
    exact hh
  have he := hb _ _ _ _ hf
  rw [Setup.balance,Setup.balance] at he
  change _ ≤ difference c a b ω at hd
  change correction _ v _ / _ - _ - (correction _ u _ / _ - _) ≤ _ at he
  rw [debt,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply]
  have ha := (abs_le.mp (a.error c 0 u ω)).1
  have hb := (abs_le.mp (b.error c (0+1) v ω)).2
  linear_combination ha + hb + hd + he

theorem toll_lower (hg : FrameAt g c) (a b : End g) (ha : 0 ≤ A) (B : ℝ) :
    ∀ᵐ ω ∂inputs c.Λ, -debt c a b ω ≤ toll c 0 0 a b A B ω := by
  filter_upwards [quote_bound hg a b] with ω hw
  apply le_csInf (Set.insert_nonempty _ _)
  rintro q (rfl|⟨x,hx,rfl⟩)
  · exact (neg_nonpos.mpr (debt_nonneg _ _ _ _)).trans ha
  exact (hw x hx).trans (le_max_right _ _)

theorem mean_lower (hg : FrameAt g c) (i k : ℤ) (a b : End g) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    -208000000 ≤ ∫ ω, toll c i k a b A B ω ∂inputs c.Λ := by
  rw [toll_mean hg]
  have h := debt_small hg a b
  have h' := integral_mono_ae h.int.neg (toll_integrable ha hb c 0 0 a b)
    (toll_lower hg a b ha B)
  apply le_trans _ h'
  simp only [Pi.neg_apply,integral_neg,neg_le_neg_iff]
  exact (integral_mono h.int h.int.abs (fun _ => le_abs_self _)).trans h.bound

end
end KPZ.SelectedPaths.Arms
