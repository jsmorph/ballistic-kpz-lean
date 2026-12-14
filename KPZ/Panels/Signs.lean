module

public import KPZ.Panels.Sweep

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Junction Comparison Savings

abbrev Signs (k : ℕ) := Fin k → Bool

def sign {k : ℕ} (σ : Signs k) (i : ℕ) : ℝ :=
  if h : i < k then (if σ ⟨i,h⟩ then 1 else -1) else 1

def weighted {k : ℕ} (σ : Signs k) (f : ℕ → ℝ) :=
  ∑ i ∈ Finset.range k, sign σ i * (f (i+1)-f i)

def shearing {k : ℕ} (T : ℕ) (M : ℝ) (σ : Signs k) (x : ℝ) :=
  M*weighted σ (fun i => min x ((i*T:ℕ):ℝ))

def signedMove {k : ℕ} (c : Setup) (X : ℤ → ℤ) (T : ℕ) (σ : Signs k) (a : ℕ) :=
  weighted σ (fun i => atRow c X (min a (i*T)))

def matching (c : Setup) (X : ℤ → ℤ) (N T : ℕ) : Signs (N/T+1) :=
  fun i => decide (atRow c X (min N (i.val*T)) ≤ atRow c X (min N ((i.val+1)*T)))

variable {k T i N a b : ℕ} {c : Setup} {X : ℤ → ℤ} {M : ℝ}

theorem sign_cases (σ : Signs k) (i : ℕ) : sign σ i = 1 ∨ sign σ i = -1 := by
  unfold sign
  split
  · split <;> simp
  exact .inl rfl

theorem sign_abs (σ : Signs k) (i : ℕ) : |sign σ i| = 1 := by
  rcases sign_cases σ i with h|h <;> simp [h]

theorem weighted_on {α : Type*} [LinearOrder α] {l : ℕ → α}
    (hl : Monotone l) (σ : Signs k) (f : α → ℝ) (hi : i < k)
    {x y : α} (hx : l i ≤ x) (hxy : x ≤ y) (hy : y ≤ l (i+1)) :
    weighted σ (fun j => f (min y (l j))) - weighted σ (fun j => f (min x (l j))) =
      sign σ i * (f y-f x) := by
  simp only [weighted]
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · rw [min_eq_left hy,min_eq_left (hxy.trans hy),min_eq_right hx,min_eq_right (hx.trans hxy)]
    ring
  intro j _ hj
  rcases lt_or_gt_of_ne hj with hj|hj
  · have h₁ := (hl hj.le).trans hx
    have h₂ := (hl (Nat.succ_le_of_lt hj)).trans hx
    rw [min_eq_right h₁,min_eq_right h₂,min_eq_right (h₁.trans hxy),min_eq_right (h₂.trans hxy)]
    ring
  have h₁ := hy.trans (hl (Nat.succ_le_of_lt hj))
  have h₂ := h₁.trans (hl (Nat.le_succ _))
  rw [min_eq_left h₁,min_eq_left h₂,min_eq_left (hxy.trans h₁),min_eq_left (hxy.trans h₂)]
  ring

theorem shearing_on (σ : Signs k) (hi : i < k) (ha : i*T ≤ a) (hab : a ≤ b)
    (hb : b ≤ (i+1)*T) :
    shearing T M σ b - shearing T M σ a = sign σ i*M*((b:ℝ)-a) := by
  rw [shearing,shearing,← mul_sub]
  have h := weighted_on (l := fun j => ((j*T:ℕ):ℝ))
    (fun _ _ hj => Nat.cast_le.mpr (Nat.mul_le_mul_right _ hj))
    σ id hi (Nat.cast_le.mpr ha) (Nat.cast_le.mpr hab) (Nat.cast_le.mpr hb)
  dsimp only [id_eq] at h
  rw [h]
  ring

theorem signedMove_on (c : Setup) (X : ℤ → ℤ) (σ : Signs k) (hi : i < k)
    (ha : i*T ≤ a) (hab : a ≤ b) (hb : b ≤ (i+1)*T) :
    signedMove c X T σ b - signedMove c X T σ a =
      sign σ i*((atRow c X b:ℝ)-atRow c X a) :=
  weighted_on (l := fun j => j*T) (fun _ _ hj => Nat.mul_le_mul_right _ hj)
    σ (fun t => (atRow c X t:ℝ)) hi ha hab hb

theorem signedMove_zero (c : Setup) (X : ℤ → ℤ) (T : ℕ) (σ : Signs k) :
    signedMove c X T σ 0 = 0 := by simp [signedMove,weighted]

theorem shearing_zero (T : ℕ) (M : ℝ) (σ : Signs k) : shearing T M σ 0 = 0 := by
  simp only [shearing,weighted,min_eq_left (Nat.cast_nonneg (α := ℝ) _),sub_self,mul_zero,
    Finset.sum_const_zero]

theorem matching_value (c : Setup) (X : ℤ → ℤ) (hi : i < N/T+1) :
    sign (matching c X N T) i *
      ((atRow c X (min N ((i+1)*T)):ℝ)-atRow c X (min N (i*T))) =
      |(atRow c X (min N ((i+1)*T)):ℝ)-atRow c X (min N (i*T))| := by
  simp only [sign,hi,dite_eq_left,matching,decide_eq_true_eq]
  split
  next h => rw [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr h)),one_mul]
  next h =>
    rw [abs_of_nonpos (sub_nonpos.mpr (Int.cast_le.mpr (le_of_not_ge h))),neg_one_mul]

theorem matching_bound (c : Setup) (X : ℤ → ℤ) (N : ℕ) (hT : 0 < T) :
    movement c X N T ≤ signedMove c X T (matching c X N T) N := by
  simp only [movement,signedMove,weighted,Finset.sum_range_succ]
  apply le_add_of_le_of_nonneg
  · apply Finset.sum_le_sum
    intro i hi
    have hm := Finset.mem_range.mp hi
    have h₁ := (Nat.le_div_iff_mul_le hT).mp hm.le
    have h₂ := (Nat.le_div_iff_mul_le hT).mp (Nat.succ_le_of_lt hm)
    rw [matching_value c X (Nat.lt_succ_of_lt hm),min_eq_right h₁,min_eq_right h₂]
  rw [matching_value c X (Nat.lt_succ_self _)]
  exact abs_nonneg _

end
end KPZ.Panels
