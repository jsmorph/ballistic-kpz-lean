module

public import KPZ.TiltLaw.Local
public import KPZ.TiltLaw.Translation

@[expose] public section

namespace KPZ.TiltLaw

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Drift Equilibrium KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T V : ℝ≥0} {w : Pair}
  {n m j : ℕ}

theorem compare_one (hg : localized τ (addDrift g w)) (hd : localized τ (addDrift d w))
    (hr : ∀ x, offer τ (addDrift g w) y y ≤ offer τ (addDrift g w) y x → |x-y| ≤ r)
    (he : ∀ x, |x-y| ≤ r → g x - g y - (d x - d y) ≤ c) :
    gain τ g y w - gain τ d y w ≤ c := by
  have hm := hg.maximizes y
  obtain ⟨x,hx⟩ := hm.1
  have h := he x (hr x ((hm.2 (Set.mem_range_self y)).trans_eq hx.symm))
  have ht := (hd.maximizes y).2 (Set.mem_range_self x)
  simp only [gain,offer,addDrift,ContinuousMap.add_apply] at hx ht ⊢
  linarith only [hx,ht,h]

theorem expected_error (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (τ : Time) (p : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {n j : ℕ}, 0 < n → j ∈ Finset.range n → ∀ y, |y| = radius n j →
      Integrable (gain τ (ramp n p) y) (σ.prod ν : Measure Pair) ∧
      |(∫ w, gain τ (ramp n p) y w ∂(σ.prod ν : Measure Pair)) -
       (∫ w, gain τ (linearDrift (nearby n p j)) 0 w ∂(σ.prod ν : Measure Pair))| ≤
        |p/(n:ℝ)| * B := by
  obtain ⟨C,hC,h⟩ := norms hρ hl |p|.toNNReal τ.val.toNNReal (q := 2)
    (by norm_num) (by norm_num)
  let B := C*W₀ τ
  have hB : 0 ≤ B := mul_nonneg (zero_le_one.trans hC) (hl.width_pos _).le
  refine ⟨B+B*B+B*B,by positivity,fun {n j} hn hj y hy => ?_⟩
  obtain ⟨R,_,_,hR,hd,hg⟩ := h τ (Real.le_coe_toNNReal _) y
  have h₁ := ramp_lip hn (Real.le_coe_toNNReal |p|)
  have h₂ := linearDrift_lipschitz ((nearby_bound hn p j).trans (Real.le_coe_toNNReal _))
  have hi := (hg _ h₁).finite.integrable (by norm_num)
  have hi' := (hg _ h₂).finite.integrable (by norm_num)
  have hs := hR.mul (r := 1) hR
  have hc := ((hR.down (q := 1) (by norm_num)).add hs le_rfl).add hs le_rfl
  have hk := hc.finite.integrable le_rfl
  refine ⟨hi,?_⟩
  rw [← gain_mean hρ hl τ _ y,← integral_sub hi hi']
  refine abs_integral_le_integral_abs.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hc.mean le_rfl)) (abs_nonneg _))
  rw [← integral_const_mul]
  refine integral_mono_ae (hi.sub hi').abs (hk.const_mul _) ?_
  filter_upwards [hd,Drift.optimized hρ hl] with w hd' ho
  change |gain τ (ramp n p) y w - gain τ (linearDrift (nearby n p j)) y w| ≤
    |p/(n:ℝ)| * (R w + R w*R w + R w*R w)
  rw [show R w + R w*R w + R w*R w = R w+2*R w^2 by ring]
  apply abs_sub_le_iff.mpr
  constructor
  · exact compare_one (ho τ _ h₁) (ho τ _ h₂) (hd' _ h₁)
      (fun x hx => (le_abs_self _).trans (ramp_compare hn hj p hy hx))
  apply compare_one (ho τ _ h₂) (ho τ _ h₁) (hd' _ h₂)
  intro x hx
  rw [← neg_sub]
  exact (neg_le_abs _).trans (ramp_compare hn hj p hy hx)


theorem log_ratio (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) (τ : Time) (p : ℝ) :
    ∃ K : ℝ, ∀ {n : ℕ}, 0 < n → ∃ F, Shift σ (ramp n p) F ∧
      Integrable (ratio τ (ramp n p) F) (σ.prod ν : Measure Pair) ∧
      |∫ w, ratio τ (ramp n p) F w ∂(σ.prod ν : Measure Pair)| ≤ K/n := by
  obtain ⟨B,hB,he⟩ := expected_error hρ hl τ p
  refine ⟨|p| / V * (2*|p| * B),fun {n} hn => ?_⟩
  obtain ⟨F,hF,hr⟩ := ramp_shift h hV hn p
  have hj (j : ℕ) (hj : j ∈ Finset.range n) :
      Integrable (jump τ n p j) (σ.prod ν : Measure Pair) ∧
      |∫ w, jump τ n p j w ∂(σ.prod ν : Measure Pair)| ≤ 2*|p/(n:ℝ)| * B := by
    have hz := (Nat.cast_nonneg (α := ℝ) n).trans (radius_ge n j)
    obtain ⟨hi,h₁⟩ := he hn hj _ (abs_of_nonneg hz)
    obtain ⟨hi',h₂⟩ := he hn hj _ ((abs_neg _).trans (abs_of_nonneg hz))
    refine ⟨hi.sub hi',?_⟩
    unfold jump
    rw [integral_sub hi hi']
    apply abs_sub_le_iff.mpr
    rw [abs_sub_le_iff] at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  have hm := fun j hj' => (hj j hj').1
  refine ⟨F,hF,?_,?_⟩
  · rw [funext (hr τ)]
    exact (integrable_finsetSum _ hm).const_mul _
  simp_rw [hr τ]
  rw [integral_const_mul,abs_mul,integral_finsetSum _ hm]
  apply le_trans (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun j hj' => (hj j hj').2))) (abs_nonneg _))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,abs_div,abs_div,
    abs_of_pos (NNReal.coe_pos.mpr hV),abs_of_pos (Nat.cast_pos.mpr hn : 0 < (n:ℝ))]
  field_simp
  exact le_rfl

end
end KPZ.TiltLaw
