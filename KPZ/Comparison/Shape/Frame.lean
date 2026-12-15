module

public import KPZ.Comparison.Shape.Wait

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}
  {N l m : ℕ} {n : ℝ≥0} {a d e u : ℝ}
  {S : Set ℝ} {f g : ℝ} {o : ℤ}

structure Frame (n : ℝ≥0) (M a d : ℝ) (l : ℕ) (j k : ℤ) : Prop where
  left : atGrid l j ≤ a
  left' : a < atGrid l (j+1)
  right : atGrid l k ≤ d
  right' : d < atGrid l (k+1)
  first : -(2*n:ℝ) ≤ atGrid l j
  last : atGrid l (k+1) ≤ 2*n
  order : j ≤ k
  size : tick l ≤ n
  above : d-a ≤ 2*M*tick l
  below : M*tick l ≤ d-a ∨ (l = 0 ∧ d-a ≤ M)

theorem locate (l : ℕ) (a : ℝ) : ∃ j : ℤ, atGrid l j ≤ a ∧ a < atGrid l (j+1) := by
  have hp : 0 < (tick l:ℝ) := tick_pos l
  exact ⟨⌊a/tick l⌋,(le_div_iff₀ hp).mp (Int.floor_le _),by
    rw [atGrid,Int.cast_add,Int.cast_one,← div_lt_iff₀ hp]
    exact Int.lt_floor_add_one _⟩

theorem tick_zero : tick 0 = 1 := pow_zero _

theorem choose_tick (hn : 1 ≤ n) (hM : 4 ≤ M) (ha : -(n:ℝ) ≤ a) (hd : d ≤ n)
    (h : a < d) :
    ∃ l : ℕ, tick l ≤ n ∧ d-a ≤ 2*M*tick l ∧
      (M*tick l ≤ d-a ∨ (l = 0 ∧ d-a ≤ M)) := by
  have hm : 0 < M := by linarith
  rcases le_total (d-a) M with hs|hs
  · exact ⟨0,by rwa [tick_zero],by rw [tick_zero,NNReal.coe_one]; linarith,.inr ⟨rfl,hs⟩⟩
  obtain ⟨l,hl,hl'⟩ := exists_nat_pow_near ((one_le_div hm).mpr hs) (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ hm,← tick_real] at hl
  rw [div_lt_iff₀ hm,pow_succ,← tick_real] at hl'
  have hp : 0 < (tick l:ℝ) := tick_pos l
  exact ⟨l,by
    change (tick l:ℝ) ≤ n
    linarith only [ha,hd,h,hl,hp,mul_le_mul_of_nonneg_left hM hp.le],by linarith,.inl (by linarith)⟩

theorem grid_mono (l : ℕ) : StrictMono (atGrid l) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hij : (i:ℝ)<j)
    (NNReal.coe_pos.mpr (tick_pos _))

theorem frame (hn : 1 ≤ n) (hM : 4 ≤ M) (ha : -(n:ℝ) ≤ a) (hd : d ≤ n) (h : a < d) :
    ∃ l j k, Frame n M a d l j k := by
  obtain ⟨l,hl,h₀,h₁⟩ := choose_tick hn hM ha hd h
  obtain ⟨j,hj,hj'⟩ := locate l a
  obtain ⟨k,hk,hk'⟩ := locate l d
  have hv : (tick l:ℝ) ≤ n := hl
  have he := (grid_mono l).lt_iff_lt.mp (hj.trans_lt (h.trans hk'))
  exact ⟨l,j,k,hj,hj',hk,hk',by rw [next_grid] at hj'; linarith,
    by rw [next_grid]; linarith,by omega,hl,h₀,h₁⟩

namespace Frame

variable (hf : Frame n M a d l j k)
include hf

theorem outer_index : 1 ≤ k+1-j := by have := hf.order; omega

theorem outer_width : ((k+1-j:ℤ):ℝ) ≤ 2*M+2 := by
  have hp : 0 < (tick l:ℝ) := tick_pos l
  have hl := hf.left'
  have hr := hf.right
  have hu := hf.above
  apply le_of_mul_le_mul_right _ hp
  unfold atGrid at hl hr
  push_cast at *
  linarith

theorem first_abs : |atGrid l j| ≤ 2*n :=
  abs_le.mpr ⟨hf.first,((grid_mono l).monotone (show j ≤ k+1 by have := hf.order; omega)).trans hf.last⟩

theorem left_last : atGrid l (j+1) ≤ 2*n :=
  ((grid_mono l).monotone (show j+1 ≤ k+1 by have := hf.order; omega)).trans hf.last

theorem right_first : -(2*n:ℝ) ≤ atGrid l k :=
  hf.first.trans ((grid_mono l).monotone hf.order)

theorem second_abs : |atGrid l (j+1)| ≤ 2*n :=
  abs_le.mpr ⟨hf.first.trans (before_next _ _).le,hf.left_last⟩

theorem outer_times :
    d-a ≤ atGrid l (k+1) - atGrid l j ∧ atGrid l (k+1) - atGrid l j ≤ d-a+2*tick l := by
  have hl := hf.left'
  have hr := hf.right
  rw [next_grid] at hl
  exact ⟨by linarith only [hf.left,hf.right'],by rw [next_grid]; linarith⟩

theorem inner_times :
    atGrid l k - atGrid l (j+1) ≤ d-a ∧ d-a-2*tick l ≤ atGrid l k - atGrid l (j+1) := by
  have hl := hf.left
  have hr := hf.right'
  rw [next_grid] at hr
  exact ⟨by linarith only [hf.left',hf.right],by rw [next_grid]; linarith⟩

theorem inner_order (hM : 4 ≤ M) (h : M*tick l ≤ d-a) : j+1 < k := by
  apply (grid_mono l).lt_iff_lt.mp
  have hp : 0 < (tick l:ℝ) := tick_pos l
  linarith only [mul_le_mul_of_nonneg_right hM hp.le,h,hp,hf.inner_times.2]

theorem time_bounds (hM : 4 ≤ M) (h : a < d) :
    tick l ≤ max 1 (duration a d) ∧ (↑(max 1 (duration a d) : ℝ≥0) : ℝ) ≤ 2*M*tick l := by
  have hp : 1 ≤ (tick l:ℝ) := NNReal.coe_one.symm.le.trans (tick_one _)
  constructor
  · rcases hf.below with ht|⟨ht,_⟩
    · apply le_trans _ (le_max_right _ _)
      rw [← NNReal.coe_le_coe,span h.le]
      linarith only [ht,mul_le_mul_of_nonneg_right hM (zero_le_one.trans hp),hp]
    · rw [ht,tick_zero]
      exact le_max_left _ _
  rw [NNReal.coe_max,NNReal.coe_one,span h.le]
  exact max_le (one_le_mul_of_one_le_of_one_le (by linarith) hp) hf.above

end Frame

end
end KPZ.Comparison.Shape
