module

public import KPZ.Sharp.AlarmTours

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower

def rowPoint (g : Grid) (c : Setup) (X : ℤ → ℤ) (H l : ℕ) : Point :=
  (l,⌊ordinate g c (siteAt c X (l*H))/g.σ⌋)

def rise (g : Grid) (F : ℕ → ℝ) (H i : ℕ) := (F ((i+1)*H)-F (i*H))/g.σ

variable {g : Grid} {c : Setup} {H L N i : ℕ} {F : ℕ → ℝ}
  {X : ℤ → ℤ} {v : Vertex}

theorem rowPoint_bounds (g : Grid) (c : Setup) (X : ℤ → ℤ) (H l : ℕ) :
    ((rowPoint g c X H l).2:ℝ)*g.σ ≤ ordinate g c (siteAt c X (l*H)) ∧
    ordinate g c (siteAt c X (l*H)) < ((rowPoint g c X H l).2+1:ℝ)*g.σ :=
  ⟨(le_div_iff₀ g.σ_pos).mp (Int.floor_le _),(div_lt_iff₀ g.σ_pos).mp
    (Int.lt_floor_add_one _)⟩

theorem rowPoint_zero (g : Grid) (c : Setup) (hx : X 0 = 0) (H : ℕ) :
    rowPoint g c X H 0 = 0 := by
  rw [rowPoint,ordinate_eq,time_at,space_at]
  simp [Panels.layer,hx]

theorem rowPoint_injective (g : Grid) (c : Setup) (X : ℤ → ℤ) (H : ℕ) :
    Function.Injective (rowPoint g c X H) :=
  fun _ _ h => Int.ofNat_injective (congrArg Prod.fst h)

theorem rise_nonneg (g : Grid) (hm : Monotone F) (H i : ℕ) : 0 ≤ rise g F H i :=
  div_nonneg (sub_nonneg.mpr (hm (Nat.mul_le_mul_right _ (Nat.le_succ _)))) g.σ_pos.le

theorem rise_total (hm : Monotone F) (h₀ : F 0 = 0) (hN : L*H ≤ N) (g : Grid) :
    ∑ i ∈ Finset.range L, rise g F H i ≤ F N/g.σ := by
  unfold rise
  rw [← Finset.sum_div,Finset.sum_range_sub (fun i => F (i*H)),Nat.zero_mul,h₀,sub_zero]
  exact div_le_div_of_nonneg_right (hm hN) g.σ_pos.le

theorem Bound.row_step (h : Bound g c X N F) (hi : (i+1)*H ≤ N) :
    (Lattice.step (rowPoint g c X H i) (rowPoint g c X H (i+1)):ℝ) ≤ 2+rise g F H i := by
  have ht := Nat.mul_le_mul_right H (Nat.le_succ i)
  have h₁ := h _ _ ht hi _ _ (at_here _ _ le_rfl ht) (at_here _ _ ht le_rfl)
  have he := rowPoint_bounds g c X H i
  have hf := rowPoint_bounds g c X H (i+1)
  rw [Lattice.step,Nat.cast_add,show (rowPoint g c X H (i+1)).1 - (rowPoint g c X H i).1 = 1
    by simp [rowPoint],Int.natAbs_one,Nat.cast_one,Comparison.abs_cast,Int.cast_sub,rise,
    ← sub_le_iff_le_add',le_div_iff₀ g.σ_pos]
  rcases le_total ((rowPoint g c X H i).2:ℝ) (rowPoint g c X H (i+1)).2 with hb|hb
  · rw [abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith only [he,hf,abs_le.mp h₁]
  rw [abs_of_nonpos (sub_nonpos.mpr hb)]
  linarith only [he,hf,abs_le.mp h₁]

theorem Bound.row_tour (h : Bound g c X N F) (hm : Monotone F) (h₀ : F 0 = 0)
    (hx : X 0 = 0) (hN : L*H ≤ N) (hs : F N/g.σ ≤ L) :
    ItineraryBound L (rowPoint g c X H) := by
  refine ⟨rowPoint_injective _ _ _ _,(visit_grid _ _).mono ?_⟩
  rw [rowPoint_zero _ _ hx,show Lattice.step 0 0 = 0 by simp [Lattice.step],zero_add,
    ← Nat.cast_le (α := ℝ),Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
  have he := Finset.sum_le_sum (s := Finset.range L) fun i hi =>
    h.row_step ((Nat.mul_le_mul_right _ (Finset.mem_range.mp hi)).trans hN)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  linarith only [he,rise_total hm h₀ hN g,hs,Nat.cast_nonneg (α := ℝ) L]

theorem Bound.row_band (h : Bound g c X N F) (hg : FrameAt g c) (a : ℤ)
    (hi : (i+1)*H ≤ N) (hr : rise g F H i ≤ 1)
    (hv : Here c (moved g c a X) (i*H) ((i+1)*H) v) :
    band g c ((rowPoint g c X H i).2+a) v := by
  have ht := Nat.mul_le_mul_right H (Nat.le_succ i)
  have he := h _ _ ht hi _ _ (at_here _ _ le_rfl ht) (moved_here hv)
  rw [hg.move_ordinate,abs_le] at he
  rw [rise,div_le_iff₀ g.σ_pos] at hr
  rw [band,Int.cast_add,abs_le]
  constructor <;> linarith only [he,hr,rowPoint_bounds g c X H i,g.s_eq,g.σ_pos]

end
end KPZ.Sharp
