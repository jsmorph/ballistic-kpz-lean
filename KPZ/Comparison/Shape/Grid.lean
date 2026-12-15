module

public import KPZ.Comparison.Shape.Weight

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}
  {N l m : ℕ} {n : ℝ≥0} {a d e u : ℝ}

def OnGrid (q ε M C p : ℝ) (n : ℝ≥0) (r : ℝ) (ρ : Timeline) :=
  ∀ (l : ℕ) (j k : ℤ), tick l ≤ n → |atGrid l j| ≤ 2*n → 1 ≤ k → (k:ℝ) ≤ M →
    ∀ i : ℤ, Raw false i (maxSpeed*gridWidth l k+C*weight n (tick l) i r)
      (ρ (atGrid l j,atGrid l (j+k))) ∧
      ∀ y : ℤ, Estimate q ε (gridWidth l k) (C*weight n (tick l) i r)
        (C*weight n (tick l) i r^p*beta (tick l)) i y (ρ (atGrid l j,atGrid l (j+k)))

theorem beta_grid (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ M) (l : ℕ) :
    beta (gridWidth l k) ≤ M*beta (tick l) := by
  have hh : (1:ℝ≥0) ≤ k.toNat := by exact_mod_cast (show 1 ≤ k.toNat by omega)
  refine (beta_scale_upper (tick_pos l) hh).trans ?_
  apply mul_le_mul_of_nonneg_right _ (beta_pos _).le
  rw [NNReal.coe_natCast,← Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ k)]
  exact hk'

theorem level_scale (hC : 0 ≤ C) (hp : 1 ≤ p) (hD : C*A ≤ D)
    (hD' : C*A^p*M ≤ D) (ha : 0 ≤ A) (hr : 1 ≤ r) (hu : 1 ≤ u)
    (hur : u ≤ A*r) (ht : beta t ≤ M*beta T) :
    C*u ≤ D*r ∧ C*u^p*beta t ≤ D*r^p*beta T := by
  have hr' := zero_lt_one.trans_le hr
  have hu' := zero_lt_one.trans_le hu
  have hp' := zero_lt_one.trans_le hp
  constructor
  · exact ((mul_le_mul_of_nonneg_left hur hC).trans_eq
      (mul_assoc C A r).symm).trans (mul_le_mul_of_nonneg_right hD hr'.le)
  calc
    _ ≤ C*(A*r)^p*(M*beta T) := by
      have := beta_pos t
      gcongr
    _ = C*A^p*M*r^p*beta T := by rw [Real.mul_rpow ha hr'.le]; ring
    _ ≤ D*r^p*beta T := by have := beta_pos T; gcongr

theorem GridEvent.onGrid (h : GridEvent q ε C p r N ρ) (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hM : 1 ≤ M) (hD : C*(16+2*M) ≤ D) (hD' : C*(16+2*M)^p*M ≤ D)
    (hN : tick N ≤ n) (hn : n < tick (N+1)) (hr : 1 ≤ r) :
    OnGrid q ε M D p n r ρ := by
  intro l j k hl hj hk hk' i
  let t := gridWidth l k
  let b := i / (cellSize t:ℤ)
  have hi : i ∈ cell (cellSize t) b :=
    mem_cell (cellSize_pos ((tick_pos _).trans_le (width_le hk _))) _
  have ht := (tick_pos _).trans_le hl
  have hm := zero_lt_one.trans_le hM
  obtain ⟨h₁,h₂⟩ := level_scale hC hp hD hD' (by positivity)
    (hr.trans (weight_ge ht _ _ _)) (hr.trans (level_ge _ _ _ _ _ _))
    (level_le hN hn hl hj hk hk' hi hr) (beta_grid hk hk' _)
  obtain ⟨h₃,h₄⟩ := h l j k b hk
  exact ⟨fun x m hs => (h₃ _ hi x m hs).trans (add_le_add le_rfl h₁),
    fun y => (h₄ _ hi y).mono h₁ h₂⟩

theorem on_grid (h : Endpoint.Hypotheses) (hq : Cone q) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hM : 1 ≤ M) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ n : ℝ≥0, 1 ≤ n → ∀ r : ℝ, 1 ≤ r →
      Except process (C*exp (-r)) (OnGrid q ε M C p n r) := by
  obtain ⟨C,p,hC,hp,hh⟩ := grid_event h hq hε hε'
  let D := C*(16+2*M)+C*(16+2*M)^p*M+C*factor*factor*factor*factor
  have hf := zero_lt_one.trans_le factor_one
  have hc := zero_lt_one.trans_le hC
  have hm := zero_lt_one.trans_le hM
  have hd : C*(16+2*M) ≤ D := by unfold D; exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hd' : C*(16+2*M)^p*M ≤ D := by
    unfold D
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hd'' : C*factor*factor*factor*factor ≤ D := le_add_of_nonneg_left (by positivity)
  refine ⟨D,p,(one_le_mul_of_one_le_of_one_le hC (by linarith)).trans hd,hp,?_⟩
  intro n hn r hr
  obtain ⟨N,hN,hn'⟩ := tick_near hn
  apply ((hh N r hr).mono (mul_le_mul_of_nonneg_right hd'' (exp_pos _).le)).imp
  exact fun _ h₀ => h₀.onGrid hc.le hp hM hd hd' hN hn' hr

end
end KPZ.Comparison.Shape
