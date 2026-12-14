module

public import KPZ.Panels.Cover
public import KPZ.Panels.Paths
public import KPZ.Junction.Budget

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Junction Comparison

def peak (c : Setup) (X : ℤ → ℤ) (i : ℕ) :=
  (segment c X i (i+1)).sup fun x => (x.2-atRow c X i).natAbs

def variation (c : Setup) (X : ℤ → ℤ) (N : ℕ) :=
  ∑ i ∈ Finset.range N, (peak c X i+1)

variable {c : Setup} {X : ℤ → ℤ} {i j a b N d : ℕ} {x : Point}

theorem peak_spec (c : Setup) (X : ℤ → ℤ) (i : ℕ) :
    ∃ x ∈ segment c X i (i+1), peak c X i = (x.2-atRow c X i).natAbs :=
  Finset.exists_mem_eq_sup _ ⟨sample c X i,sample_mem le_rfl (Nat.le_succ _)⟩ _

theorem peak_bound (hx : x ∈ segment c X i (i+1)) :
    (x.2-atRow c X i).natAbs ≤ peak c X i := Finset.le_sup (f := fun x : Point =>
      (x.2-atRow c X i).natAbs) hx

theorem variation_succ (c : Setup) (X : ℤ → ℤ) (i : ℕ) :
    variation c X (i+1) = variation c X i + peak c X i + 1 := by
  rw [variation,Finset.sum_range_succ,variation,add_assoc]

theorem variation_mono (c : Setup) (X : ℤ → ℤ) : StrictMono (variation c X) :=
  strictMono_nat_of_lt_succ fun i => by rw [variation_succ]; omega

theorem variation_eq (c : Setup) (X : ℤ → ℤ) (i : ℕ) :
    variation c X i = (∑ j ∈ Finset.range i, peak c X j) + i := by
  simp [variation,Finset.sum_add_distrib]

theorem variation_ge (c : Setup) (X : ℤ → ℤ) (i : ℕ) : i ≤ variation c X i := by
  rw [variation_eq]
  omega

theorem piece_range (hab : a ≤ b) (hx : x ∈ segment c X a b) :
    (x.2-atRow c X a).natAbs + variation c X a ≤ variation c X b := by
  induction b,hab using Nat.le_induction generalizing x with
  | base =>
    rw [segment_same,Finset.mem_singleton] at hx
    subst x
    simp [sample]
  | succ n hn ih =>
    rw [segment_join hn (Nat.le_succ n),Finset.mem_union] at hx
    rw [variation_succ]
    rcases hx with hx|hx
    · exact (ih hx).trans (by omega)
    have ha := ih (sample_mem hn le_rfl)
    have hb := peak_bound hx
    simp only [sample] at ha
    omega

theorem at_range (hab : a ≤ b) :
    (atRow c X b-atRow c X a).natAbs + variation c X a ≤ variation c X b :=
  piece_range hab (sample_mem hab le_rfl)

theorem movement_bound (c : Setup) (X : ℤ → ℤ) (N T : ℕ) :
    movement c X N T ≤ variation c X N := by
  let f := fun i : ℕ => (variation c X (i*T):ℝ)
  calc
    _ ≤ ∑ i ∈ Finset.range (N/T), (f (i+1)-f i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [le_sub_iff_add_le,← Int.cast_sub,← abs_cast]
      unfold f
      exact_mod_cast at_range (c := c) (X := X) (Nat.mul_le_mul_right T (Nat.le_succ i))
    _ ≤ _ := by
      rw [Finset.sum_range_sub]
      exact sub_le_self _ (Nat.cast_nonneg _) |>.trans
        (Nat.cast_le.mpr ((variation_mono c X).monotone (Nat.div_mul_le_self N T)))

theorem peak_excess (c : Setup) (X : ℤ → ℤ) (i : ℕ) :
    excess 0 (segment c X i (i+1)) ≤ 2*peak c X i := by
  apply excess_le (by positivity)
  intro x hx y hy
  have h₁ := peak_bound hx
  have h₂ := peak_bound hy
  rw [speedGap,zero_mul,sub_zero,← Int.cast_sub,← abs_cast]
  exact_mod_cast (show (y.2-x.2).natAbs ≤ 2*peak c X i by omega)

theorem unit_excess (c : Setup) (X : ℤ → ℤ) (N : ℕ) :
    totalExcess c X 0 N 1 ≤ 2*variation c X N := by
  simp only [totalExcess,Nat.div_one,mul_one,Finset.sum_range_succ,min_eq_right (Nat.le_succ _)]
  have he := excess_same c X N 0
  have hx : ∑ i ∈ Finset.range N, excess 0 (segment c X i (min (i+1) N)) ≤
      ∑ i ∈ Finset.range N, 2*(peak c X i:ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [min_eq_left (Nat.succ_le_of_lt (Finset.mem_range.mp hi))]
    exact peak_excess c X i
  rw [← Finset.mul_sum,← Nat.cast_sum] at hx
  rw [variation_eq,Nat.cast_add]
  linarith only [hx,he,Nat.cast_nonneg (α := ℝ) N]

theorem segment_size (c : Setup) (X : ℤ → ℤ) (i : ℕ) :
    (segment c X i (i+1)).card ≤ 4*(peak c X i+1) := by
  let a := atRow c X i
  let r := (peak c X i : ℤ)
  have hs : segment c X i (i+1) ⊆
      Finset.Icc (i:ℤ) (i+1) ×ˢ Finset.Icc (a-r) (a+r) := by
    intro x hx
    have ht := segment_rows hx
    have hv := peak_bound hx
    simp only [Finset.mem_product,Finset.mem_Icc,a,r]
    omega
  apply (Finset.card_le_card hs).trans
  rw [Finset.card_product,Int.card_Icc,Int.card_Icc,
    show ((i:ℤ)+1+1-i).toNat = 2 by omega]
  unfold a r
  omega

theorem size_to (c : Setup) (X : ℤ → ℤ) (N : ℕ) :
    (segment c X 0 N).card ≤ 4*variation c X N + 1 := by
  induction N with
  | zero => simp [segment_same]
  | succ n ih =>
    rw [segment_join (Nat.zero_le n) (show n ≤ n+1 by omega)]
    apply (Finset.card_union_le _ _).trans
    rw [variation_succ]
    have := segment_size c X n
    omega

theorem cells_size (c : Setup) (X : ℤ → ℤ) (N d : ℕ) :
    (cells c X N d).card ≤ (4*variation c X N+1)*(2*d+1)^2 := by
  refine Finset.card_biUnion_le.trans ?_
  simp only [Junction.ball_size,Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (size_to c X N)

end
end KPZ.Panels
