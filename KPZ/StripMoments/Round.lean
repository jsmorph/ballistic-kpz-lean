module

public import KPZ.StripMoments.Value
public import KPZ.Barrier.Continuous.Read
public import KPZ.Barrier.Continuous.Lift

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Intervals HeightMoments

variable {τ t : ℝ≥0} {n m L : ℕ} {R c e a p q r s : ℝ} {D B : Box}
  {Z : Zone} {ω ν : Sample n} {S U : Set ℤ}

variable {ξ : Timeline}

theorem Good.steps (h : Good t τ ξ) (D : Box) (n : ℕ) :
    Steps D (rows n τ ξ) (fun i => ξ (0,(i:ℝ)*τ) D) := by
  constructor
  · simp only [Nat.cast_zero,zero_mul,h.zero]
    rfl
  intro i
  refine ⟨rows n τ ξ i D,?_,List.Sublist.refl _⟩
  have hi : (i.val:ℝ)*τ ≤ (↑(i.val+1:ℕ):ℝ)*τ :=
    mul_le_mul_of_nonneg_right (by simp) τ.coe_nonneg
  rw [h.append _ (scheduled _ _ _) _ (scheduled _ _ _) hi]
  rfl

private theorem rounded (he : (n:ℝ)*τ=t) (hτ : τ ≤ 1)
    (hn : (n:ℝ) ≤ t+1) {f : ℝ → ℝ} (hm : MonotoneOn f (times t τ))
    (hu : Under t f r) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    speed*((j:ℝ)-i) - (f (j*τ)-f (i*τ)) ≤ r+speed := by
  rcases hij.eq_or_lt with rfl|hij
  · simpa using add_nonneg hu.nonneg speed_pos.le
  have hτ' : (τ:ℝ) ≤ 1 := by exact_mod_cast hτ
  have h₀ := mul_le_of_le_one_right (Nat.cast_nonneg i) hτ'
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (sub_nonneg.mpr hτ')
  have h₂ : ((j-1:ℕ):ℝ) = (j:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have h₃ : ((j-1:ℕ):ℝ) ≤ j*τ := by rw [h₂]; linarith only [h₁,he,hn]
  have h₄ : ((j-1:ℕ):ℝ) ≤ t :=
    h₃.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) τ.coe_nonneg).trans_eq he)
  have h₅ : (i:ℝ) ≤ (↑(j-1:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have ha := cut_nat i (h₅.trans h₄)
  have hb := cut_nat (j-1) h₄
  have hh := hu _ ha _ hb h₅
  rw [h₂] at hh
  have hc := hm (Or.inl hb) (scheduled _ _ _) h₃
  rw [h₂] at hc
  linarith only [hh,hc,hm (scheduled _ _ _) (Or.inl ha) h₀]

theorem Good.read (h : Good t τ ξ) (hc : Coherent (rows n τ ξ))
    (he : (n:ℝ)*τ=t) (hτ : τ ≤ 1) (hn : (n:ℝ) ≤ t+1)
    (hp : Through D t S U ξ r) : Crossing D (rows n τ ξ) S U (r+speed) := by
  obtain ⟨p,⟨x,hx,y,hy,hd,hi⟩,hu⟩ := hp
  refine (h.steps D n).read (x := x) (y := y) (p := p) hc ?_ hx hy hd ?_
  · simpa only [he] using hi
  exact fun _ _ hij hj => rounded he hτ hn (h.monotone D p) hu hij hj

end

end KPZ.Barrier.RealTime
