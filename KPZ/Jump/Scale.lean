module

public import KPZ.Jump.Uniform

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

def short (t : ℝ) := 1/t^19

def buffer (t : ℝ) := 1/t^18

def AtScale (t : ℝ) (τ : Time) : Prop := τ.val = 1/t^30

theorem AtScale.height (h : AtScale t τ) (ht : 0 < t) :
    canonicalHeight τ = 1/t^10 := by
  rw [← pow_left_inj₀ (canonicalHeight_pos τ).le (by positivity) (by decide : 3 ≠ 0),
    canonicalHeight_cube,h]
  ring

theorem AtScale.width (h : AtScale t τ) (ht : 0 < t) :
    canonicalWidth τ = 1/t^20 := by rw [canonicalWidth_sq,h.height ht];ring

theorem AtScale.small (h : AtScale t τ) (ht : 1 ≤ t) : τ.val ≤ 1 := by
  rw [h]
  exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ ht) |>.trans (by norm_num)

theorem short_pos (ht : 0 < t) : 0 < short t := by unfold short;positivity

theorem short_le (ht : 1 ≤ t) : short t ≤ 1 :=
  (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ ht)).trans (by norm_num)

theorem buffer_pos (ht : 0 < t) : 0 < buffer t := by unfold buffer;positivity

theorem buffer_short (ht : 2 ≤ t) : 2*short t ≤ buffer t := by
  have ht' : 0 < t := by linarith
  unfold short buffer
  field_simp
  exact ht

theorem Uniform.mono (h : Uniform σ ν τ d δ K) (he : δ ≤ ε) :
    Uniform σ ν τ d ε K := by
  refine ⟨h.normal,h.time,h.length,h.short,h.error.trans_le he,h.factor,
    fun y => (h.nearby y).mono (pow_le_pow_left₀ h.error.le he _),h.norm,?_⟩
  intro M hM ι _ a b hab hm hs g hg B hB φ hφ
  apply (h.product M hM ι a b hab hm hs g hg B hB φ hφ).trans
  have hc := cost_pos (zero_lt_one.trans_le hB) (Fintype.card ι)
  have hM' := zero_lt_one.trans_le hM
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.error.le he _) (by positivity)

theorem polylog (p : ℝ) (hC : 0 < C) (hB : 0 < B) (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, C*(B*log t)^p ≤ t^a := by
  have h := (isLittleO_log_rpow_rpow_atTop p ha).def
    (by positivity : 0 < 1/(C*B^p))
  filter_upwards [h,eventually_ge_atTop 1] with t ht h₁
  have ht' := zero_lt_one.trans_le h₁
  simp only [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos ht' a)] at ht
  rw [mul_rpow hB.le (log_nonneg h₁),← mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht)
    (show 0 ≤ C*B^p by positivity)).trans_eq (by field_simp)

theorem parameter (p : ℝ) (hC : 0 < C) (N : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∃ u : ℝ, 1 ≤ u ∧ C*u^p ≤ t ∧ C*exp (-u/2) ≤ 1/t^N := by
  have hN : 0 < 2*(↑(N+1:ℕ):ℝ) := by positivity
  filter_upwards [polylog p hC hN zero_lt_one,eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with t ht ht' hl
  have hx := hC.trans_le ht'
  rw [rpow_one] at ht
  refine ⟨_,one_le_mul_of_one_le_of_one_le (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) N])
    hl,ht,?_⟩
  rw [show -(2*↑(N+1:ℕ)*log t)/2 = -(↑(N+1:ℕ)*log t) by ring,
    exp_neg,exp_nat_mul,exp_log hx,pow_succ]
  field_simp
  exact ht'

theorem at_scale (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N : ℕ, ∀ᶠ t : ℝ in atTop,
      ∀ τ : Time, AtScale t τ → Uniform σ ν τ (short t) (1/t^N) K := by
  obtain ⟨C,p,K,hC,_,hK,hu⟩ := uniform h hs
  refine ⟨K,hK,fun N => ?_⟩
  filter_upwards [parameter p (zero_lt_one.trans_le hC) N,eventually_ge_atTop 1] with t ht ht' τ hτ
  obtain ⟨u,h₁,h₂,h₃⟩ := ht
  have hx := zero_lt_one.trans_le ht'
  refine (hu τ (hτ.small ht') _ _ (short_pos hx) (short_le ht') h₁ ?_ ?_).mono h₃
  · rw [hτ.width hx]
    exact (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 1/t^20)).trans_eq
      (by unfold short;field_simp)
  rw [hτ.height hx]
  apply le_trans (mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1/t^10 by positivity))
  field_simp
  exact one_le_pow₀ ht'

end
end KPZ.Jump
