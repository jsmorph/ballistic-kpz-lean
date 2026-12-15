module

public import KPZ.SelectedPaths.Arms.Aligned

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Hull Lower Sharp

noncomputable section

open Panels

variable {g : Grid} {c : Setup} {ω : Inputs} {X : ℤ → ℤ}
  {J P h L m H N : ℕ} {M : ℕ → Marked} {I : ℕ → ℤ}
  {a : Phases g} {A B : ℝ} {F : ℕ → ℝ}

theorem planned_le (hH : 40 ≤ H) (ha : 0 ≤ A) (g : Grid) (c : Setup)
    (J h : ℕ) (a : Phases g) (x : Point) (ω : Inputs) (B : ℝ) :
    planned g c J h H A B a x ω ≤ 3*H*A := by
  unfold planned
  apply (Finset.sum_le_sum (g := fun _ => A) (fun _ _ => step_le _ _ _ _ _ _ _ _ _)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (columns_size g hH x).2 ha

theorem identity_shift (g : Grid) (c : Setup) (ω : Inputs) (X : ℤ → ℤ) :
    shift (move g c (start g)) ω = ω ∧ moved g c (start g) X = X := by
  have hmove : move g c ((start g).val : ℤ) = 0 := by
    change (0,nudge g c ((start g).val : ℤ)) = (0,0)
    simp [nudge,start]
  rw [hmove,shift_zero]
  exact ⟨rfl,by ext; simp [moved,nudge,start]⟩

theorem retain (s : Schedule g c X J P h ω M I)
    (hg : FrameAt g c) (hf : Bound g c X N F) (hm : Monotone F) (hx : steps X)
    (hH : H = (m+1)*h) (hn : L*H ≤ N) (ha : 0 ≤ A) (hb : 3*h*A ≤ B) :
    let Z := ∑ i ∈ Finset.range L, rise g F H i
    let W := L*(m+1)
    ∃ S ⊆ Finset.range W, ∃ q : ℝ,
      (∑ i ∈ Finset.range L, planned g c J h H A B a (rowPoint g c X H i) ω) -
        L*(6*h*A) - 3*H*A*Z ≤ q ∧
      q+B*S.card ≤ L*(3*H*A+B)+((m:ℝ)+1)*B*Z ∧
      q ≤ debit c X ω (M W)-debit c X ω (M 0) + negativeSum c X ω S M (fun t => M (t+1)) := by
  intro Z W
  let x := rowPoint g c X H
  let v (i : ℕ) := planned g c J h H A B a (x i) ω
  let f (i : ℕ) := intervalCost c J h a I (x i).2 A B ω
  let d := change c X ω M
  have he : ((m:ℝ)+1)*(3*h*A) = 3*H*A := by rw [hH]; push_cast; ring
  have hh : 40 ≤ H := by
    have := s.gap
    apply le_trans (show 40 ≤ h by omega)
    rw [hH]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have hu (i) : v i ≤ ((m:ℝ)+1)*(3*h*A) := by
    rw [he]
    exact planned_le hh ha _ _ _ _ _ _ _ _
  have hr (i) (hi : i < L) (hz : rise g F H i ≤ 1) :
      v i-2*(3*h*A) ≤ ∑ j ∈ Finset.range m, f i (i*(m+1)+j) ∧
      ∀ j < m, penalty B d (f i) (i*(m+1)+j) ≤ 3*h*A := by
    obtain ⟨hω,hX⟩ := identity_shift g c ω X
    have hs := block_aligned (a := start g) (ω := ω) (M := M) (I := I) (J := J) (P := P)
      (by rw [hω,hX]; exact s) hg hf hH ((Nat.mul_le_mul_right _ hi).trans hn) hz
    rw [hω,hX] at hs
    constructor
    · rw [show 2*(3*(h:ℝ)*A) = 6*h*A by ring]
      exact compare (l := i) (H := H) hs a (by rw [Nat.mul_assoc,hH])
        (by rw [hH]; ring) ha B
    intro j hj
    exact price hs a (Nat.le_add_right _ _) (by omega) hx ha
  obtain ⟨y,hy,hl,hr⟩ := aggregate (by positivity) hb (rise_nonneg _ hm _) hu hr
  refine ⟨omitted W d y,Finset.filter_subset _ _,∑ t ∈ Finset.range W, y t,?_,?_,?_⟩
  · rw [he,show 2*(3*(h:ℝ)*A) = 6*h*A by ring] at hl
    exact hl
  · rw [he] at hr
    exact hr
  have hp := sum_paid hy
  have hd : ∑ t ∈ Finset.range W, d t = debit c X ω (M W) - debit c X ω (M 0) :=
    Finset.sum_range_sub (fun t => debit c X ω (M t)) W
  apply hp.trans
  rw [hd]
  apply le_of_eq
  congr 1
  unfold d change negativeSum
  simp only [neg_sub,W]

end
end KPZ.SelectedPaths.Arms
