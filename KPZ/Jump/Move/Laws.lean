module

public import KPZ.Jump.Gap.Theorem
public import KPZ.Flat.Products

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

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ μ' ζ : Measure Ω}

def Near (μ ν : Measure Ω) (ε : ℝ) :=
  ∀ φ : Ω → ℝ, Test 1 φ → |(∫ w, φ w ∂μ) - ∫ w, φ w ∂ν| ≤ ε

theorem Near.symm (h : Near μ μ' ε) : Near μ' μ ε := by
  intro φ hφ
  rw [abs_sub_comm]
  exact h φ hφ

theorem Near.trans (h : Near μ μ' ε) (h' : Near μ' ζ δ) : Near μ ζ (ε+δ) :=
  fun _ hφ => (abs_sub_le _ _ _).trans (add_le_add (h _ hφ) (h' _ hφ))

theorem Near.mono (h : Near μ μ' ε) (h' : ε ≤ δ) : Near μ μ' δ :=
  fun φ hφ => (h φ hφ).trans h'

theorem Near.map (h : Near μ μ' ε) {g : Ω → Ξ} (hg : Measurable g) :
    Near (μ.map g) (μ'.map g) ε := by
  intro φ hφ
  rw [integral_map hg.aemeasurable hφ.measurable.aestronglyMeasurable,
    integral_map hg.aemeasurable hφ.measurable.aestronglyMeasurable]
  exact h _ (hφ.comp hg)

theorem Near.prod [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (h : Near μ μ' ε)
    (ν : Measure Ξ) [IsProbabilityMeasure ν] : Near (μ.prod ν) (μ'.prod ν) ε := by
  intro φ hφ
  rw [integral_prod _ (hφ.integrable _),integral_prod _ (hφ.integrable _)]
  exact h _ (hφ.integrate_right ν)

theorem Near.event (h : Near μ μ' ε) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {s : Set Ω} (hs : MeasurableSet s) : |μ.real s - μ'.real s| ≤ ε := by
  rw [← integral_indicator_one hs,← integral_indicator_one hs]
  refine h _ ⟨measurable_const.indicator hs,fun w => ?_⟩
  simp [Set.indicator]
  split <;> norm_num

def portion (a b : ℝ) (f : Line) : Line :=
  ⟨fun x => f (clamp a b x),by unfold clamp;fun_prop⟩

def cut (l z b c : ℝ) (w : Duo) : Duo := (portion l z w.1,portion b c w.2)

def rebase (f : Line) (x : ℝ) := f - ContinuousMap.const ℝ x

def anchor (l : ℝ) (w : Duo) : Duo := (rebase w.1 (w.1 l),rebase w.2 (w.1 l))

def expand (z : ℝ) (d : Data) : Duo :=
  (d.1,d.2.2 + ContinuousMap.const ℝ (d.2.1 + d.1 z))

@[fun_prop] theorem measurable_portion (a b : ℝ) : Measurable (portion a b) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => (continuous_eval_const _).measurable

@[fun_prop] theorem measurable_cut (l z b c : ℝ) : Measurable (cut l z b c) := by
  unfold cut;fun_prop

@[fun_prop] theorem continuous_rebase : Continuous (Function.uncurry rebase) := by
  unfold Function.uncurry rebase;fun_prop

@[fun_prop] theorem continuous_anchor (l : ℝ) : Continuous (anchor l) := by
  unfold anchor rebase;fun_prop

@[fun_prop] theorem continuous_expand (z : ℝ) : Continuous (expand z) := by
  unfold expand;fun_prop

theorem portion_inside (hx : x ∈ Icc a b) (f : Line) : portion a b f x = f x := by
  change f (min (max x a) b) = f x
  rw [max_eq_left hx.1,min_eq_left hx.2]

theorem portion_eq (hab : a ≤ b) (he : ∀ x ∈ Icc a b, f x = g x) :
    portion a b f = portion a b g := by ext x; exact he _ (clamp_mem hab _)

@[simp] theorem rebase_apply (f : Line) (x y : ℝ) : rebase f x y = f y - x := rfl

theorem expand_data (hl : l ≤ z) (b c : ℝ) (w : Duo) :
    expand z (data l z b c w) = cut l z b c (anchor l w) := by
  refine Prod.ext rfl ?_
  ext x
  simp only [expand,data,cut,anchor,portion,ContinuousMap.add_apply,ContinuousMap.const_apply,
    ContinuousMap.coe_mk,rebase_apply,pin_inside (right_mem_Icc.mpr hl),pin_apply]
  ring

def source (σ : LineLaw) (ν : FieldLaw) (τ : Time) (l : ℝ) :=
  (σ.prod ν : Measure Pair).map (anchor l ∘ step τ)

instance (σ : LineLaw) (ν : FieldLaw) (τ : Time) (l : ℝ) :
    IsProbabilityMeasure (source σ ν τ l) :=
  (Measure.isProbabilityMeasure_map_iff
    (((continuous_anchor _).measurable.comp (measurable_step _)).aemeasurable)).mpr inferInstance

theorem source_law (σ : LineLaw) (ν : FieldLaw) (τ : Time) (l : ℝ) :
    MeasurePreserving (anchor l ∘ step τ) (σ.prod ν : Measure Pair) (source σ ν τ l) :=
  ⟨(continuous_anchor _).measurable.comp (measurable_step _),rfl⟩

variable {P Q₀ : FieldLaw}

theorem cut_rate (h : Normalized σ P) (h' : Normalized σ Q₀)
    (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q₀) (L N : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ τ : Time, AtScale t τ → ∀ l z b c : ℝ,
      l ≤ z → b-z = buffer t → b ≤ c → c-b ≤ t^L →
      Near ((source σ P τ l).map (cut l z b c)) ((source σ Q₀ τ l).map (cut l z b c)) (1/t^N) := by
  filter_upwards [Jump.gap h h' hs hs' L N] with t hg τ hτ l z b c hl hb hc hm φ hφ
  have hi : Measurable (fun x => φ (cut l z b c x)) := (hφ.measurable.comp (measurable_cut l z b c))
  rw [integral_map (measurable_cut _ _ _ _).aemeasurable hφ.measurable.aestronglyMeasurable,
    integral_map (measurable_cut _ _ _ _).aemeasurable hφ.measurable.aestronglyMeasurable,
    ← mean_map (source_law σ P τ l) hi,← mean_map (source_law σ Q₀ τ l) hi]
  have he := hg τ hτ l z b c hl hb hc hm _ (hφ.comp (continuous_expand z).measurable)
  simp only [Function.comp_apply,expand_data hl] at he
  exact he

end
end KPZ.Jump
