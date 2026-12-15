module

public import KPZ.Sharp.Aggregate

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Junction Hull Panels Lower

variable {g : Grid} {c : Setup} {ω : Inputs} {X : ℤ → ℤ}
  {J P h L m H N : ℕ} {M : ℕ → Marked} {I : ℕ → ℤ}
  {a : Fin g.rows} {A B : ℝ} {F : ℕ → ℝ}

theorem planned_le (hH : 40 ≤ H) (ha : 0 ≤ A) (g : Grid) (c : Setup)
    (a : Fin g.rows) (x : Point) (ω : Inputs) (B : ℝ) : planned g c H A B a x ω ≤ 3*H*A := by
  unfold planned roll
  apply (Finset.sum_le_sum (g := fun _ => A) (fun _ _ => edge_le _ _ _ _ _ _ _)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (columns_size g hH x).2 ha

theorem planned_eq (g : Grid) (c : Setup) (H : ℕ) (x : Point) (a : Fin g.rows)
    (ω : Inputs) (A B : ℝ) : planned g c H A B a x ω =
      bill g c (left g H x) (right g H x) (x.2+a) A B (shift (move g c a) ω) := rfl

theorem block_aligned (s : Schedule g c (moved g c a X) J P h (shift (move g c a) ω) M I)
    (hg : FrameAt g c) (hf : Bound g c X N F)
    (hH : H = (m+1)*h) {l : ℕ} (hl : (l+1)*H ≤ N) (hz : rise g F H l ≤ 1) :
    Aligned g c (moved g c a X) J P h (shift (move g c a) ω) M I
      (l*(m+1)) (l*(m+1)+m+1) (rowPoint g c X H l).2 a := by
  refine ⟨s,hg,?_⟩
  rw [show l*(m+1)+m+1 = (l+1)*(m+1) by ring,Nat.mul_assoc,Nat.mul_assoc,← hH]
  exact fun _ hv => hf.row_band hg a hl hz hv

theorem retain (s : Schedule g c (moved g c a X) J P h (shift (move g c a) ω) M I)
    (hg : FrameAt g c) (hf : Bound g c X N F) (hm : Monotone F) (hx : steps X)
    (hH : H = (m+1)*h) (hn : L*H ≤ N) (ha : 0 ≤ A) (hb : 3*h*A ≤ B) :
    let Y := moved g c a X
    let η := shift (move g c a) ω
    let Z := ∑ i ∈ Finset.range L, rise g F H i
    let W := L*(m+1)
    ∃ S ⊆ Finset.range W, ∃ q : ℝ,
      (∑ i ∈ Finset.range L, planned g c H A B a (rowPoint g c X H i) ω) -
        L*(6*h*A) - 3*H*A*Z ≤ q ∧
      q+B*S.card ≤ L*(3*H*A+B)+((m:ℝ)+1)*B*Z ∧
      q ≤ debit c Y η (M W)-debit c Y η (M 0) + negativeSum c Y η S M (fun t => M (t+1)) := by
  intro Y η Z W
  let x := rowPoint g c X H
  let v (i : ℕ) := planned g c H A B a (x i) ω
  let f (i : ℕ) := payout g c I ((x i).2+a) A B η
  let d := change c Y η M
  have he : ((m:ℝ)+1)*(3*h*A) = 3*H*A := by rw [hH]; push_cast; ring
  have hh : 40 ≤ H := by
    have := s.gap
    apply le_trans (show 40 ≤ h by omega)
    rw [hH]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have hu (i) : v i ≤ ((m:ℝ)+1)*(3*h*A) := by
    rw [he]
    exact planned_le hh ha _ _ _ _ _ _
  have hr (i) (hi : i < L) (hz : rise g F H i ≤ 1) :
      v i-2*(3*h*A) ≤ ∑ j ∈ Finset.range m, f i (i*(m+1)+j) ∧
      ∀ j < m, penalty B d (f i) (i*(m+1)+j) ≤ 3*h*A := by
    have hs := block_aligned s hg hf hH ((Nat.mul_le_mul_right _ hi).trans hn) hz
    constructor
    · rw [show 2*(3*(h:ℝ)*A) = 6*h*A by ring]
      exact hs.compare (l := i) (H := H) (by rw [Nat.mul_assoc,hH])
        (by rw [hH]; ring) ha B
    intro j hj
    exact hs.price (Nat.le_add_right _ _) (by omega) (moved_steps hx _ _ _) ha
  obtain ⟨y,hy,hl,hr⟩ := aggregate (by positivity) hb (rise_nonneg _ hm _) hu hr
  refine ⟨omitted W d y,Finset.filter_subset _ _,∑ t ∈ Finset.range W, y t,?_,?_,?_⟩
  · rw [he,show 2*(3*(h:ℝ)*A) = 6*h*A by ring] at hl
    exact hl
  · rw [he] at hr
    exact hr
  have hp := sum_paid hy
  have hd : ∑ t ∈ Finset.range W, d t = debit c Y η (M W) - debit c Y η (M 0) :=
    Finset.sum_range_sub (fun t => debit c Y η (M t)) W
  apply hp.trans
  rw [hd]
  apply le_of_eq
  congr 1
  unfold d change negativeSum
  simp only [neg_sub,W]

end
end KPZ.Sharp
