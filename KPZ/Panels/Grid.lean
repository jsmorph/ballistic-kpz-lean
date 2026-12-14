module

public import KPZ.Panels.Length

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Junction KPZ.Lattice

def blocks (N T : ℕ) := N/T-3

def gridPoint (c : Setup) (X : ℤ → ℤ) (T i : ℕ) : Point :=
  (i,atRow c X (i*T)/(T:ℤ))

def gridLength (D N T : ℕ) := (D+5)*(N/T+1)

variable {c : Setup} {X : ℤ → ℤ} {N n i j T D : ℕ}

theorem blocks_le (N T : ℕ) : blocks N T ≤ N/T := Nat.sub_le _ _

theorem blocks_four (hi : i < blocks N T) : i+4 ≤ N/T := by unfold blocks at hi; omega

theorem blocks_end (hi : i < blocks N T) : (i+4)*T ≤ N :=
  (Nat.mul_le_mul_right T (blocks_four hi)).trans (Nat.div_mul_le_self _ _)

theorem blocks_bound (N T : ℕ) : blocks N T * T ≤ N :=
  (Nat.mul_le_mul_right T (blocks_le N T)).trans (Nat.div_mul_le_self _ _)

theorem blocks_lower (N : ℕ) (ht : 0 < T) : N < blocks N T * T + 4*T := by
  have h : N/T+1 ≤ blocks N T + 4 := by unfold blocks; omega
  rw [← Nat.add_mul,mul_comm]
  exact (Nat.lt_mul_div_succ N ht).trans_le (Nat.mul_le_mul_left _ h)

theorem visit_grid (g : ℕ → Point) (n : ℕ) :
    Tour 0 (step 0 (g 0) + ∑ i ∈ Finset.range n, step (g i) (g (i+1)))
      ((Finset.range n).image g) := by
  have h (k : ℕ) (hk : k ≤ n) :
      Tour (g k) (∑ i ∈ Finset.Ico k n, step (g i) (g (i+1))) ((Finset.Ico k n).image g) := by
    induction hk using Nat.decreasingInduction with
    | self => simp only [Finset.Ico_self,Finset.image_empty]; exact .empty _ _
    | of_succ k hk ih =>
      have he : Finset.Ico k n = insert k (Finset.Ico (k+1) n) := by
        ext i
        simp only [Finset.mem_Ico,Finset.mem_insert]
        omega
      rw [he,Finset.sum_insert (by simp),Finset.image_insert]
      exact (ih.change_start (x := g k) le_rfl).with_site (by simp [step])
  rw [Finset.range_eq_Ico]
  exact (h 0 (Nat.zero_le n)).change_start le_rfl

theorem div_diff (x y : ℤ) (ht : 0 < T) :
    (x/(T:ℤ)-y/(T:ℤ)).natAbs*T ≤ (x-y).natAbs+T := by
  have ht' : 0 < (T:ℤ) := by omega
  have hx := (Int.ediv_eq_iff_of_pos ht').mp (rfl : x/(T:ℤ) = x/T)
  have hy := (Int.ediv_eq_iff_of_pos ht').mp (rfl : y/(T:ℤ) = y/T)
  have h : ((x/(T:ℤ)-y/(T:ℤ))*(T:ℤ)).natAbs ≤ (x-y).natAbs+T := by
    rw [sub_mul]
    omega
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using h

theorem grid_start (c : Setup) (X : ℤ → ℤ) (ht : 0 < T) :
    step 0 (gridPoint c X T 0)*T ≤ (atRow c X 0).natAbs+T := by
  simpa [step,gridPoint] using div_diff (atRow c X 0) 0 ht

theorem grid_step (c : Setup) (X : ℤ → ℤ) (ht : 0 < T) (i : ℕ) :
    step (gridPoint c X T i) (gridPoint c X T (i+1))*T + variation c X (i*T) ≤
      2*T + variation c X ((i+1)*T) := by
  have hx := div_diff (atRow c X ((i+1)*T)) (atRow c X (i*T)) ht
  have hy := at_range (c := c) (X := X)
    (a := i*T) (b := (i+1)*T) (Nat.mul_le_mul_right _ (Nat.le_succ i))
  simp only [step,gridPoint,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,
    Int.natAbs_one,Nat.add_mul,one_mul] at hx hy ⊢
  omega

theorem grid_cost (c : Setup) (X : ℤ → ℤ) (ht : 0 < T) (n : ℕ) :
    (step 0 (gridPoint c X T 0) + ∑ i ∈ Finset.range n,
      step (gridPoint c X T i) (gridPoint c X T (i+1)))*T ≤
      (atRow c X 0).natAbs + T + 2*(n*T) + variation c X (n*T) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,add_zero,Nat.zero_mul]
    have := grid_start c X ht
    omega
  | succ n ih =>
    rw [Finset.sum_range_succ,← Nat.add_assoc,Nat.add_mul]
    have := grid_step c X ht n
    rw [show 2*(n.succ*T) = 2*(n*T) + 2*T by rw [Nat.succ_mul n T,Nat.mul_add]]
    omega

theorem gridLength_large (D N T : ℕ) : N/T ≤ gridLength D N T := by
  unfold gridLength
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem gridLength_bound (hn : T ≤ N) (D : ℕ) :
    (gridLength D N T+1)*T ≤ 2*(D+6)*N := by
  have hv := Nat.div_mul_le_self N T
  have hx := Nat.mul_le_mul_left (D+5) (show (N/T+1)*T ≤ 2*N by rw [Nat.succ_mul]; omega)
  unfold gridLength
  rw [Nat.add_mul,one_mul,Nat.mul_assoc]
  linarith only [hx,hn]

theorem grid_tour (ht : 0 < T) (hb : (atRow c X 0).natAbs ≤ N)
    (hv : variation c X N ≤ D*N) :
    Tour 0 (gridLength D N T) ((Finset.range (blocks N T)).image (gridPoint c X T)) := by
  have he := ((variation_mono c X).monotone (blocks_bound N T)).trans hv
  apply (visit_grid _ _).mono
  apply le_of_mul_le_mul_right _ ht
  apply (grid_cost _ _ ht _).trans
  have hm : N < (N/T+1)*T := by rw [mul_comm]; exact Nat.lt_mul_div_succ N ht
  have hT : T ≤ (N/T+1)*T := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have := blocks_bound N T
  unfold gridLength
  rw [Nat.mul_assoc,Nat.add_mul]
  have hd := Nat.mul_le_mul_left D hm.le
  omega

end
end KPZ.Panels
