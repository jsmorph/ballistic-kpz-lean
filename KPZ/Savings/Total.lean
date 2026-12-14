module

public import KPZ.Savings.Curve

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice
noncomputable section

open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {D L : ℕ} {k z : Point} {A B M : ℝ}

open scoped NNReal

variable {R m b : ℕ} {C u v τ : ℝ} {H : ℝ≥0} {g : ℝ → ℝ} {c : Bool}
  {p : Corner} {l : List Point}

def factor (R b : ℕ) : ℝ := b * (Fintype.card (Junction.Class R):ℝ)

theorem factor_nonneg (R b : ℕ) : 0 ≤ factor R b := by unfold factor; positivity

def totalBound (R b D : ℕ) (C M A : ℝ) (L n : ℕ) :=
  factor R b * (3*C*(n+1) + (collisionRate D M+1)*((2*L:ℕ)+1:ℝ)/A)

theorem total_le {a : Junction.Class R → ℝ} {r : ℝ}
    (h : ∀ i, a i ≤ r) (b : ℕ) : b * ∑ i, a i ≤ factor R b * r := by
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h i))
    (Nat.cast_nonneg (α := ℝ) b)).trans
  rw [Finset.card_univ,nsmul_eq_mul,factor,mul_assoc]

theorem total_mean (h : ∀ i : Junction.Class R, Grid μ (grid Z i) B C M)
    (hA : 0 < A) (b D : ℕ) (z : Point) (L : ℕ)
    (e : Junction.Class R → Point ≃ Point) (x : Point) (n : ℕ) :
    Integrable (total Z R b L D A z e x n) μ ∧
      ∫ ω, total Z R b L D A z e x n ω ∂μ ≤ totalBound R b D C M A L n := by
  have hi (i) := (h i).allowance_mean hA D (shrink R z) (2*L) (e i) x n
  unfold total
  refine ⟨(integrable_finsetSum _ (fun i _ => (hi i).1)).const_mul (b:ℝ),?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hi i).1)]
  apply total_le _ b
  intro i
  apply (hi i).2.trans
  have hc := (h i).positive
  gcongr <;> linarith

theorem total_eventual (h : ∀ i : Junction.Class R, Grid μ (grid Z i) B C M)
    (hA : 0 < A) (b D : ℕ) (z : Point)
    (e : Junction.Class R → Point ≃ Point) (x : Point) :
    ∀ᵐ ω ∂μ, ∀ᶠ L : ℕ in atTop, ∀ n : ℕ,
      total Z R b L D A z e x n ω ≤ totalBound R b D C M A L n := by
  have ht : ∀ᵐ ω ∂μ, ∀ᶠ l : ℕ in atTop, ∀ i : Junction.Class R, ∀ n : ℕ,
      allowance (grid Z i) D A (shrink R z) l (e i) x n ω ≤
        3*C*(n+1) + (collisionRate D M+1)*(l+1)/A := by
    simp only [eventually_all]
    intro i
    exact (h i).allowance_eventual hA D (shrink R z) (e i) x
  filter_upwards [ht] with ω hω
  obtain ⟨l,hl⟩ := eventually_atTop.mp hω
  filter_upwards [eventually_ge_atTop l] with L hL
  intro n
  exact total_le (fun i => hl (2*L) (by omega) i n) b

variable {F : ℝ}

def leading (R b : ℕ) (C : ℝ) := factor R b * (12*C)

def lowerOrder (R b m : ℕ) (τ : ℝ) (H : ℝ≥0) (C M : ℝ) :=
  factor R b * (3*C*(4*padding m τ+1) + 2*(collisionRate (clearance m τ H) M + 1))

theorem extent_bound (hF : 1 ≤ F) (hτ : 0 ≤ τ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (extent ⌊F⌋₊ τ u v:ℝ) ≤ 4*(F*u+v/F) + 4*padding ⌊F⌋₊ τ := by
  let m := ⌊F⌋₊
  have hm : (1:ℝ) ≤ m := by exact_mod_cast Nat.floor_pos.mpr hF
  have hf : 0 < F := by linarith
  have he : 0 < (m:ℝ) := by linarith
  have hm' : F ≤ 2*m := by linarith [show F < m+1 from Nat.lt_floor_add_one F]
  have h₁ : v/m ≤ 2*(v/F) := by
    rw [← mul_div_assoc,div_le_div_iff₀ he hf]
    linarith [mul_le_mul_of_nonneg_left hm' hv]
  have h₂ : (m:ℝ)*u ≤ F*u := mul_le_mul_of_nonneg_right (Nat.floor_le hf.le) hu
  have h₃ := padding_pos m hτ
  apply (Nat.floor_le (by change 0 ≤ 2*((m:ℝ)*u+v/m)+4*padding m τ; positivity)).trans
  change 2*((m:ℝ)*u+v/m)+4*padding m τ ≤ 4*(F*u+v/F)+4*padding m τ
  linarith [mul_nonneg hf.le hu]

theorem total_bound (R b L : ℕ) (H : ℝ≥0) (M : ℝ) (hC : 0 ≤ C)
    (hF : 1 ≤ F) (hτ : 0 ≤ τ) (hA : 0 < A) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    totalBound R b (clearance ⌊F⌋₊ τ H) C M A L (extent ⌊F⌋₊ τ u v) ≤
      leading R b C * (F*u+v/F) + lowerOrder R b ⌊F⌋₊ τ H C M * (1+(L+1)/A) := by
  let m := ⌊F⌋₊
  let E := collisionRate (clearance m τ H) M+1
  have hE : 0 ≤ E := add_nonneg (collisionRate_nonneg _ _) zero_le_one
  have hh : 0 ≤ 3*C*(4*padding m τ+1) := by have := padding_pos m hτ; positivity
  rw [totalBound,leading,lowerOrder,mul_assoc (factor _ _),mul_assoc (factor _ _),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (factor_nonneg R b)
  have h₁ := mul_le_mul_of_nonneg_left (extent_bound hF hτ hu hv) hC
  have h₂ : E*(((2*L:ℕ):ℝ)+1)/A ≤ 2*E*((L:ℝ)+1)/A := by
    apply div_le_div_of_nonneg_right _ hA.le
    push_cast
    linarith
  apply (add_le_add le_rfl h₂).trans
  have h₃ := mul_nonneg hh (show 0 ≤ ((L:ℝ)+1)/A by positivity)
  change 3*C*(extent m τ u v+1:ℝ)+2*E*(L+1)/A ≤
    12*C*(F*u+v/F) + (3*C*(4*padding m τ+1)+2*E)*(1+((L:ℝ)+1)/A)
  change C*(extent m τ u v:ℝ) ≤ C*(4*(F*u+v/F)+4*padding m τ) at h₁
  rw [mul_div_assoc (2*E)]
  linarith

end
end KPZ.Savings
