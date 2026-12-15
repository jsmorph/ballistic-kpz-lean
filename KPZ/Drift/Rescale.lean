module

public import KPZ.Drift.Tilt

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open ProbabilityTheory
variable {V : ℝ≥0}
variable {j : ℝ → ℝ} {n m : ℕ}

namespace Parabola

def index (n : ℕ) : ℝ := (n:ℝ)+1
theorem index_ge (n : ℕ) : 1 ≤ index n := le_add_of_nonneg_left (Nat.cast_nonneg _)
theorem index_pos (n : ℕ) : 0 < index n := zero_lt_one.trans_le (index_ge n)
theorem index_limit : Tendsto index atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

def step (n : ℕ) : Time := ⟨1/(index n)^12,div_pos zero_lt_one (pow_pos (index_pos _) _)⟩

theorem step_le (n : ℕ) : (step n).val ≤ 1 :=
  one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (index_ge n)) |>.trans_eq one_div_one

theorem step_val (n : ℕ) : (step n).val = 1/(index n)^12 := rfl

def size (W₀ : Curve) (n : ℕ) := (index n)^2 * W₀ (step n)

theorem size_pos (hl : Converges ρ κ A₀ W₀ σ ν) (n : ℕ) :
    0 < size W₀ n := mul_pos (pow_pos (index_pos _) _) (hl.width_pos _)

theorem scales (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) (hj : LinearCurrent σ ν j) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n,
      A₀ (step n) ≤ K/index n^4 ∧ W₀ (step n) ≤ K/index n^8 ∧
      size W₀ n ≤ K/index n^6 ∧ √(size W₀ n) ≤ K/index n^3 := by
  obtain ⟨C,hC,hc⟩ := cubic hρ hl h hV hj
  obtain ⟨_,D,_,hD,hd⟩ := scale_window hρ hl h
  let L := max 1 C
  let K := max L (D*L^2/V)
  have hL₀ : 1 ≤ L := le_max_left _ _
  have hL := zero_lt_one.trans_le hL₀
  have hLK : L ≤ K := le_max_left _ _
  have hK := hL₀.trans hLK
  have hK' := zero_lt_one.trans_le hK
  have hv := NNReal.coe_pos.mpr hV
  refine ⟨K,hK,fun n => ?_⟩
  have ht := index_pos n
  have ha : A₀ (step n) ≤ L/index n^4 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [div_pow,← pow_mul,show 4*3 = 12 by decide]
    have h₀ := hc _ (step_le n)
    rw [step_val,mul_one_div] at h₀
    exact h₀.trans (div_le_div_of_nonneg_right
      ((le_max_right 1 C).trans (le_self_pow₀ hL₀ (by decide))) (by positivity))
  have hw : W₀ (step n) ≤ K/index n^8 := by
    have h₀ := (hd (step n)).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hl.height_pos _).le ha 2) hD.le)
    rw [div_pow,← pow_mul,show 4*2 = 8 by decide,← mul_div_assoc] at h₀
    apply le_trans _ (div_le_div_of_nonneg_right (le_max_right L (D*L^2/V)) (by positivity))
    rw [div_right_comm,le_div_iff₀' hv]
    exact h₀
  have hs : size W₀ n ≤ K/index n^6 := by
    apply le_trans (mul_le_mul_of_nonneg_left hw (sq_nonneg _))
    exact le_of_eq (by field_simp)
  refine ⟨ha.trans (div_le_div_of_nonneg_right hLK (by positivity)),hw,hs,?_⟩
  apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [div_pow,← pow_mul,show 3*2 = 6 by decide]
  exact hs.trans (div_le_div_of_nonneg_right (le_self_pow₀ hK (by decide)) (by positivity))

theorem vanishing (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : ∀ n, size W₀ n ≤ K/index n^6) :
    Tendsto (size W₀) atTop (𝓝 0) :=
  squeeze_zero (fun n => (size_pos hl n).le) h
    (((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp index_limit).const_div_atTop _)

theorem cut_limit (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hj : LinearCurrent σ ν j) (hw : ∀ n, W₀ (step n) ≤ K/index n^8) (p : ℝ) :
    Tendsto (fun n => (index n)^12 * cutMean σ ν (step n) (size W₀ n) p)
      atTop (𝓝 (j p)) := by
  obtain ⟨D,hD,he⟩ := cut_error hρ hl hj p
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun n => dist_nonneg) _
    (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp index_limit).const_div_atTop (D*K))
  intro n
  have ht := index_pos n
  have hs := hl.width_pos (step n)
  have hu := mul_le_mul_of_nonneg_left (he _ (step_le n) _ (size_pos hl n))
    (show 0 ≤ (index n)^12 by positivity)
  rw [← abs_of_pos (pow_pos ht 12),← abs_mul,abs_of_pos (pow_pos ht 12),mul_sub,step_val,
    show index n^12*(1/index n^12*j p) = j p by field_simp] at hu
  rw [Real.dist_eq]
  apply hu.trans
  calc
    _ = D*W₀ (step n)*index n^6 := by rw [size]; field_simp
    _ ≤ D*(K/index n^8)*index n^6 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw n) hD) (by positivity)
    _ = _ := by simp only [Function.comp_apply];field_simp

end Parabola

end
end KPZ.Drift
