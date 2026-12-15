module

public import KPZ.Drift.ZoomTheorem
public import KPZ.Slabs.Rate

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
open Intrinsic
variable {F : Passage} {s t : ℝ}

open Geodesics
variable {μ : ProbabilityMeasure ℝ}

private theorem terminal (τ : Time) (F : Passage) (x : ℝ) :
    Free.terminal (Slabs.dilate τ F) x = fieldAt F 0 τ.val τ.property 0 x := by
  simp [Free.terminal,Slabs.dilate,Slabs.stretch,fieldAt]

theorem zoom_maximum (hV : 0 < V) (h : Free.Coercive η F) (hη : 0 < η) (τ : Time) :
    Slabs.maximum τ F = ell V^2 * Slabs.maximum τ (zoomField V F) := by
  have he := ell_pos hV
  obtain ⟨y,hy⟩ := h.attained hη τ.property 0
  let v := fieldAt F 0 τ.val τ.property 0 y
  have h₁ : Slabs.maximum τ F = v := by
    refine Free.maximum_eq (x := y) (fun x => ?_) (terminal τ F y)
    rw [terminal]
    exact hy x
  have h₂ : Slabs.maximum τ (zoomField V F) = (ell V^2)⁻¹*v := by
    refine Free.maximum_eq (x := y/ell V) (fun x => ?_) ?_
    · rw [terminal,zoom_fieldAt,mul_zero]
      exact mul_le_mul_of_nonneg_left (hy _) (by positivity)
    rw [terminal,zoom_fieldAt,mul_zero,mul_div_cancel₀ _ he.ne']
  rw [h₁,h₂,mul_inv_cancel_left₀ (by positivity : ell V^2 ≠ 0)]

theorem zoom_realizes (hl : Converges ρ κ A₀ W₀ σ ν) (hV : 0 < V)
    (hf : Slabs.Realizes (zoomFieldLaw V ν) μ a) :
    Slabs.Realizes ν μ (ell V^2*a) := by
  intro T hT
  let τ : Time := ⟨T,hT⟩
  obtain ⟨η,hη,h⟩ := hl.coercivity
  have he : IdentDistrib (Slabs.maximum τ) (fun F => ell V^2*Slabs.maximum τ (zoomField V F))
      (ν : Measure Passage) (ν : Measure Passage) :=
    IdentDistrib.of_ae_eq (Slabs.measurable_maximum _).aemeasurable
      (h.mono fun _ hF => zoom_maximum hV hF hη τ)
  have hi : IdentDistrib (fun F => Slabs.maximum τ (zoomField V F)) (Slabs.maximum τ)
      (ν : Measure Passage) (zoomFieldLaw V ν : Measure Passage) := by
    have hp := zoomField_map V ν
    refine ⟨((Slabs.measurable_maximum _).comp hp.measurable).aemeasurable,
      (Slabs.measurable_maximum _).aemeasurable,?_⟩
    rw [← hp.map_eq,Measure.map_map (Slabs.measurable_maximum _) hp.measurable]
    rfl
  have hh := he.trans ((hi.trans (hf T hT)).comp
    (show Measurable (fun x : ℝ => ell V^2*x) from by fun_prop))
  simpa only [Function.comp_def,mul_assoc] using hh

theorem flat_coefficient (hl : Converges ρ κ A₀ W₀ σ ν) (hV : 0 < V)
    (hf : Slabs.Realizes (zoomFieldLaw V ν) μ (cubeScale 4)⁻¹) :
    ∃ a : ℝ, 0 < a ∧ Slabs.Realizes ν μ a ∧ a^3 = (V:ℝ)^2/16 := by
  refine ⟨_,mul_pos (sq_pos_of_pos (ell_pos hV))
    (inv_pos.mpr (cubeScale_pos (by norm_num))),zoom_realizes hl hV hf,?_⟩
  rw [mul_pow,inv_pow,cubeScale_cube,← pow_mul,mul_comm 2 3,pow_mul,ell_cube]
  push_cast
  ring

def standardRate : ℝ≥0 := ⟨4*√3,by positivity⟩

theorem pressure_rate (hl : Converges ρ κ A₀ W₀ σ ν) (hV : 0 < V)
    (hf : Slabs.Realizes (zoomFieldLaw V ν) μ (cubeScale 4)⁻¹)
    (hμ : GOERightTail (μ : Measure ℝ)) : V = standardRate := by
  obtain ⟨a,ha,he,hd⟩ := flat_coefficient hl hV hf
  exact NNReal.eq (he.rate ha hl.large hl.kernel hμ hd)

def FlatIdentification (ρ : ProbabilityMeasure Profile) (μ : ProbabilityMeasure ℝ) : Prop :=
  ∀ {κ : ℕ → ℕ} {A₀ W₀ : Curve} {σ : LineLaw} {ν : FieldLaw} {V : ℝ≥0},
    Converges ρ κ A₀ W₀ σ ν → Brownian.Law σ V → 0 < V →
    Normalized (zoomLineLaw V σ) (zoomFieldLaw V ν) →
    Slabs.Realizes (zoomFieldLaw V ν) μ (cubeScale 4)⁻¹

/-- A flat maximum in normalized units determines both the pressure coefficient
and the variance rate of every subsequential profile. -/
theorem comparison_rate (hρ : StationarySlopes ρ)
    (hb : ∀ {κ : ℕ → ℕ} {A₀ W₀ : Curve} {σ : LineLaw} {ν : FieldLaw},
      Converges ρ κ A₀ W₀ σ ν → ∃ V : ℝ≥0, 0 < V ∧ Brownian.Law σ V)
    (hf : FlatIdentification ρ μ) (hμ : GOERightTail (μ : Measure ℝ)) :
    Slabs.ComparisonRate μ standardRate ∧
    ∀ {κ : ℕ → ℕ} {A₀ W₀ : Curve} {σ : LineLaw} {ν : FieldLaw},
      Converges ρ κ A₀ W₀ σ ν → Brownian.Law σ standardRate := by
  have h {κ : ℕ → ℕ} {A₀ W₀ : Curve} {σ : LineLaw} {ν : FieldLaw}
      (hl : Converges ρ κ A₀ W₀ σ ν) :
      Brownian.Law σ standardRate ∧
        ∃ a : ℝ, 0 < a ∧ Slabs.Realizes ν μ a ∧ a^3 = (standardRate:ℝ)^2/16 := by
    obtain ⟨V,hV,hb'⟩ := hb hl
    have hi := hf hl hb' hV (zoom_normalized hρ hl hb' hV)
    rw [← pressure_rate hl hV hi hμ]
    exact ⟨hb',flat_coefficient hl hV hi⟩
  refine ⟨?_,fun hl => (h hl).1⟩
  intro κ hk ν ht
  obtain ⟨A,W,σ,ν',φ,hφ,hl⟩ := Profiles.subsequence hρ hk
  have he : ν' = ν := tendsto_nhds_unique hl.kernel (ht.comp hφ.tendsto_atTop)
  subst ν'
  exact (h hl).2

end
end KPZ.Drift
