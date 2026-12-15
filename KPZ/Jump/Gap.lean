module

public import KPZ.Jump.Single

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

variable {U₀ : Line → ℝ}

def observable (τ : Time) (b c : ℝ) (w : Pair) := pin b c (Profiles.evolve τ w)

def bridge (τ : Time) (a b : ℝ) (w : Pair) :=
  Drift.gap a b w.1 + clip (gain τ 0 b w)

@[fun_prop] theorem measurable_observable (τ : Time) (b c : ℝ) :
    Measurable (observable τ b c) := (measurable_pin _ _).comp (measurable_evolve _)

@[fun_prop] theorem measurable_bridge (τ : Time) (a b : ℝ) :
    Measurable (bridge τ a b) := ((continuous_gap _ _).measurable.comp measurable_fst).add
      (continuous_clip.measurable.comp (measurable_gain _ _ _))

def centered (σ : LineLaw) (ν : FieldLaw) (τ : Time) (a b c p : ℝ) (U : Line → ℝ) :=
  ∫ w, atom p 0 (gain τ (Drift.segment a b p) b w) *
    U (observable τ b c (addDrift (Drift.segment a b p) w)) ∂(σ.prod ν : Measure Pair)

def coupled (τ : Time) (a b c p : ℝ) (U : Line → ℝ) (w : Pair) :=
  atom 0 p (gain τ (Drift.segment a b p) a w) *
    (atom p 0 (gain τ (Drift.segment a b p) b w) *
      U (observable τ b c (addDrift (Drift.segment a b p) w)))

def pinnedMean (σ : LineLaw) (b c : ℝ) (U : Line → ℝ) :=
  ∫ f, U (pin b c f) ∂(σ : Measure Line)

theorem slope_zero (a b c p : ℝ) : slope a b c p 0 = Drift.segment a b p := by
  ext x
  simp [slope,segment_apply]

theorem pin_output (τ : Time) (w : Pair) (hbc : b ≤ c) :
    pin b c (Profiles.update τ w) = observable τ b c w := by
  apply pin_eq hbc
  intro x _
  simp only [update_eval,sub_sub_sub_cancel_right]

theorem pin_segment (hab : a ≤ b) (hbc : b ≤ c) (f : Line) (p : ℝ) :
    pin b c (f+Drift.segment a b p) = pin b c f :=
  pin_increment hbc (c := Drift.segment a b p b) fun x hx => by
    rw [ContinuousMap.add_apply,segment_right hab hx.1]

theorem Uniform.coupled_mean (h : Uniform σ ν τ d δ K)
    (hab : b-a = d) (hbc : b ≤ c) (hp : |p| ≤ 1) (hU : Test 1 U₀) :
    |(∫ w, coupled τ a b c p U₀ w ∂(σ.prod ν : Measure Pair)) - pinnedMean σ b c U₀| ≤
      densityCost*(2*δ) := by
  have h₁ : a < b := sub_pos.mp (hab.symm ▸ h.length)
  have h₂ := lt_add_of_pos_right b h.length
  have hh := clipped_change h.normal h₁ h₂ (hab.le.trans h.short)
    (by simpa using h.short) hp (by norm_num : |(0:ℝ)| ≤ 1) (mul_nonneg (by norm_num) h.error.le)
    (h.unclipped a b (b+d)) (hU.comp (measurable_pin b c))
  simpa only [triple,gain_add,atom_self,mul_one,Function.comp_apply,slope_zero,pin_output _ _ hbc,
    pin_segment h₁.le hbc,coupled,pinnedMean,mul_assoc] using hh

theorem final_test (hp : |p| ≤ 1) (hU : Test 1 U₀) :
    Test (exp 1) (fun o : Observation => atom p 0 o.1 * U₀ o.2) := by
  have hn := atom_test hp (by norm_num : |(0:ℝ)| ≤ 1)
  refine ⟨(hn.measurable.comp measurable_fst).mul (hU.measurable.comp measurable_snd),fun o => ?_⟩
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hU.bound _)).trans (hn.bound _)

theorem centered_bound (σ : LineLaw) (ν : FieldLaw) (τ : Time) (a b c : ℝ)
    (hp : |p| ≤ 1) (hU : Test 1 U₀) : |centered σ ν τ a b c p U₀| ≤ exp 1 :=
  ((final_test hp hU).comp
    (measurable_observe τ b c (Drift.segment a b p))).mean (σ.prod ν : Measure Pair)

theorem apart_pair (h : b-a = d) (hd : 0 < d) (c : ℝ) : Apart d ![a,b] ![a,c] := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
  fin_cases i <;> fin_cases j <;> simp at hij h₁ h₂ h₃ h₄ <;> linarith

theorem Uniform.coupled_product (h : Uniform σ ν τ d δ K)
    (hab : b-a = d) (hbc : b ≤ c) (hM : 1 ≤ M) (hmc : c ≤ b+M*canonicalWidth τ)
    (hp : |p| ≤ 1) (hU : Test 1 U₀) :
    |(∫ w, coupled τ a b c p U₀ w ∂(σ.prod ν : Measure Pair)) -
      leftJump σ ν τ a b p * centered σ ν τ a b c p U₀| ≤ cost (exp 1) 2 * 2*(M+1)*δ^2 := by
  let φ : Fin 2 → Observation → ℝ :=
    ![fun o => atom 0 p o.1,fun o => atom p 0 o.1 * U₀ o.2]
  have hφ (i : Fin 2) : Test (exp 1) (φ i) := by
    fin_cases i
    · exact (atom_test (by norm_num) hp).comp measurable_fst
    exact final_test hp hU
  have hi : ∀ i : Fin 2, ![a,b] i ≤ ![a,c] i := by
    intro i;fin_cases i
    · exact le_rfl
    exact hbc
  have hj : ∀ i : Fin 2, ![a,c] i ≤ ![a,b] i + M*canonicalWidth τ := by
    intro i;fin_cases i
    · exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hM) (canonicalWidth_pos _).le)
    exact hmc
  have he := h.product M hM (Fin 2) _ _ hi hj (apart_pair hab h.length c)
    (fun _ => Drift.segment a b p) (fun _ => segment_lipschitz _ _ (hp.trans (by norm_num)))
    (exp 1) (one_le_exp_iff.mpr zero_le_one) _ hφ
  simp only [Fin.prod_univ_two,Fintype.card_fin,Nat.cast_ofNat] at he
  exact he

end
end KPZ.Jump
