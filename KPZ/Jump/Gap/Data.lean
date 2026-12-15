module

public import KPZ.Jump.Gap.Split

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

abbrev Duo := Line × Line
abbrev Data := Line × Observation

def step (τ : Time) (w : Pair) : Duo := (w.1,Profiles.evolve τ w)

def data (l z b c : ℝ) (w : Duo) : Data :=
  (pin l z w.1,w.2 b - w.1 z,pin b c w.2)

def localData (τ : Time) (a b c r : ℝ) (v : Split) : Data :=
  let Y := localOutput τ a r v.2
  (v.1.1,v.1.2 + Y b,pin b c Y)

def independentData (τ : Time) (l z a b c : ℝ) (v : Split) : Data :=
  (pin l z v.1.1,v.1.2 + bridge τ a b v.2,observable τ b c v.2)

@[fun_prop] theorem measurable_step (τ : Time) : Measurable (step τ) :=
  measurable_fst.prodMk (measurable_evolve _)

@[fun_prop] theorem measurable_data (l z b c : ℝ) : Measurable (data l z b c) :=
  ((measurable_pin _ _).comp measurable_fst).prodMk
    ((((continuous_eval_const _).measurable.comp measurable_snd).sub
      ((continuous_eval_const _).measurable.comp measurable_fst)).prodMk
        ((measurable_pin _ _).comp measurable_snd))

@[fun_prop] theorem measurable_localData (τ : Time) (a b c r : ℝ) :
    Measurable (localData τ a b c r) := by
  unfold localData
  fun_prop

@[fun_prop] theorem measurable_independentData (τ : Time) (l z a b c : ℝ) :
    Measurable (independentData τ l z a b c) := by
  unfold independentData
  fun_prop

theorem pin_local (h : a ≤ r) (τ : Time) (w : Pair) (y : ℝ) :
    localOutput τ a r w y =
      localOutput τ a r (pin a r w.1,w.2) y + w.1 a :=
  local_shift h τ y (fun x hx => by rw [pin_inside hx,sub_add_cancel]) _

theorem local_data (har : a ≤ r) (hbc : b ≤ c) (l z : ℝ)
    (h : ∀ y ∈ Icc b c, Profiles.evolve τ w y = localOutput τ a r w y) :
    data l z b c (step τ w) =
      localData τ a b c r ((pin l z w.1,Drift.gap z a w.1),(pin a r w.1,w.2)) := by
  have he (y) (hy : y ∈ Icc b c) := (h _ hy).trans (pin_local har τ w y)
  refine Prod.ext rfl (Prod.ext ?_ (pin_increment hbc he))
  simp only [data,step,localData,he _ (left_mem_Icc.mpr hbc),Drift.gap]
  ring

theorem independent_data (har : a ≤ r) (hbc : b ≤ c) (l z : ℝ) (v : Split)
    (h₁ : bridge τ a b v.2 = Profiles.evolve τ v.2 b - v.2.1 a)
    (h : ∀ y ∈ Icc b c, Profiles.evolve τ v.2 y = localOutput τ a r v.2 y) :
    independentData τ l z a b c v =
      localData τ a b c r ((pin l z v.1.1,v.1.2),(pin a r v.2.1,v.2.2)) := by
  have he (y) (hy : y ∈ Icc b c) := (h _ hy).trans (pin_local har τ v.2 y)
  refine Prod.ext rfl (Prod.ext ?_ (pin_increment hbc he))
  simp only [independentData,localData,h₁,he _ (left_mem_Icc.mpr hbc),add_sub_cancel_right]

theorem Uniform.independent (h : Uniform σ ν τ d δ K) (hl : l ≤ z)
    (hz : z ≤ a) (hab : b-a = d) (hbc : b ≤ c) {φ : Data → ℝ} (hφ : Test 1 φ) :
    |(∫ w, φ (data l z b c (Jump.step τ w)) ∂(σ.prod ν : Measure Pair)) -
      ∫ v, φ (independentData τ l z a b c v) ∂splitLaw σ ν z a| ≤ 8*δ^2 := by
  have har : a ≤ c+d := by linarith only [h.length,hab,hbc]
  have he := h.window hab c
  let U := φ ∘ localData τ a b c (c+d)
  have hU : Test 1 U := hφ.comp (measurable_localData _ _ _ _ _)
  have hp : MeasurePreserving Prod.snd (splitLaw σ ν z a) (σ.prod ν : Measure Pair) :=
    measurePreserving_snd
  have h₁ := (hφ.comp ((measurable_data l z b c).comp (measurable_step τ))).difference
    (hU.comp (show Measurable (fun w : Pair =>
      ((pin l z w.1,Drift.gap z a w.1),(pin a (c+d) w.1,w.2))) by fun_prop))
    zero_le_one he (fun _ hw => congrArg φ (local_data har hbc l z hw.2))
  have h₂ := (hφ.comp (measurable_independentData τ l z a b c)).difference
    (hU.comp (show Measurable (fun v : Split =>
      ((pin l z v.1.1,v.1.2),(pin a (c+d) v.2.1,v.2.2))) by fun_prop))
    zero_le_one (he.pull hp) (fun v hv => congrArg φ (independent_data har hbc l z v hv.1 hv.2))
  simp only [Function.comp_apply] at h₁ h₂
  rw [split_mean h.normal.brownian ν hl hz har hU.measurable] at h₁
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end
end KPZ.Jump
