module

public import KPZ.Geodesics.Grid

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

namespace Laws

open Intrinsic Intervals Interpolation Fields Calibration
open KPZDirectedLandscape.FieldProbability

variable {W A : ℕ → ℝ} {k : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T : ℝ≥0}
  {i j o : ℤ} {n m : ℕ} {ρ : Timeline} {w α : ℝ}

theorem vary {P Y : Type*} [TopologicalSpace P] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : ℕ → FieldLaw} (hf : Tendsto μ atTop (𝓝 ν))
    (f : C(P × Passage,Y)) {q : ℕ → P} {q₀ : P} (hq : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun j => (μ j).map (fun F => f (q j,F))) atTop
      (𝓝 (ν.map (fun F => f (q₀,F)))) := by
  apply tendsto_map_of_locallyUniformly_tendsto hf (fun j => f.curry (q j)) (f.curry q₀)
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    ((f.curry.continuous.tendsto _).comp hq)

def offset (z : R4up) (d : ℝ) : R4up :=
  ⟨(z.1.1+d,z.1.2.1,z.1.2.2.1,z.1.2.2.2),z.property⟩

def observe (d a : ℝ) (z : R4up) (F : Passage) :=
  max (F z) (max (F (offset z (-d))) (F (offset z d))-a)

@[simp] theorem observe_zero (z : R4up) (F : Passage) : observe 0 0 z F = F z := by
  have hz : offset z 0 = z := by ext <;> simp [offset]
  simp [observe,hz]

@[fun_prop] theorem continuous_observe (d a : ℝ) (z : R4up) : Continuous (observe d a z) :=
  (continuous_eval_const z).max
    (((continuous_eval_const _).max (continuous_eval_const _)).sub continuous_const)

def array (m : ℕ) : C(((Fin m → R4up) × ℝ × ℝ) × Passage,Fin m → ℝ) :=
  ⟨fun z i => observe z.1.2.1 z.1.2.2 (z.1.1 i) z.2,by
    apply continuous_pi
    intro i
    apply Continuous.max (continuous_snd.eval (by fun_prop))
    exact ((continuous_snd.eval (by unfold offset; fun_prop)).max
      (continuous_snd.eval (by unfold offset; fun_prop))).sub (by fun_prop)⟩

def marginal (ν : FieldLaw) (d a : ℝ) (z : Fin m → R4up) :=
  ν.map (fun F i => observe d a (z i) F)

theorem moving {μ : ℕ → FieldLaw} (hf : Tendsto μ atTop (𝓝 ν))
    {δ e : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    {z : Fin m → R4up} {y : ℕ → Fin m → R4up}
    (hy : ∀ i, Tendsto (fun j => y j i) atTop (𝓝 (z i))) :
    Tendsto (fun j => marginal (μ j) (δ j) (e j) (y j)) atTop (𝓝 (fieldMarginal z ν)) := by
  have h₀ : marginal ν 0 0 z = fieldMarginal z ν := by
    unfold marginal fieldMarginal
    simp only [observe_zero]
  rw [← h₀]
  exact vary hf (array m) ((tendsto_pi_nhds.mpr hy).prodMk_nhds (hd.prodMk_nhds he))

theorem law_ext (ψ : C(R4up,R4up))
    (h : ∀ m, ∀ z : Fin m → R4up, fieldMarginal (ψ ∘ z) ν = fieldMarginal z ν) :
    MeasurePreserving (fun F : Passage => F.comp ψ) (ν : Measure Passage) ν := by
  have hm := (ContinuousMap.continuous_precomp (Z := ℝ) ψ).measurable
  refine ⟨hm,?_⟩
  rw [← ProbabilityMeasure.toMeasure_map]
  apply congrArg (fun μ : FieldLaw => (μ : Measure Passage))
  apply eq_of_fieldMarginal_eq_on_dense dense_univ
  intro m z
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_fieldMarginal,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_fieldMarginal_eval _) hm,← h,
    toMeasure_fieldMarginal]
  rfl

theorem marginal_eq {δ e : ℝ} {z y : Fin m → R4up} {σ : Timeline → Timeline}
    (hs : MeasurePreserving σ process process)
    (h : ∀ i, ∀ᵐ ρ ∂process, observe δ e (y i) (Intrinsic.field n w α ρ) =
      observe δ e (z i) (Intrinsic.field n w α (σ ρ))) :
    marginal (law n w α) δ e y = marginal (law n w α) δ e z := by
  have hm (z : Fin m → R4up) : Measurable (fun F i => observe δ e (z i) F) :=
    Measurable.of_eval fun _ => (continuous_observe _ _ _).measurable
  apply ProbabilityMeasure.toMeasure_injective
  unfold marginal
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,law_eq,
    Measure.map_map (hm y) (measurable_field _ _ _),
    Measure.map_map (hm z) (measurable_field _ _ _)]
  have he := Measure.map_map (μ := process) ((hm z).comp (measurable_field n w α)) hs.measurable
  rw [hs.map_eq] at he
  rw [he]
  exact Measure.map_congr ((ae_all_iff.mpr h).mono fun _ hh => funext hh)

def Symmetric (W A : ℕ → ℝ) (ψ : C(R4up,R4up)) :=
  ∃ (δ e : ℕ → ℝ) (σ : ℕ → Timeline → Timeline),
    Tendsto δ atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
    (∀ n, MeasurePreserving (σ n) process process) ∧
    ∀ z : R4up, ∃ y x : ℕ → R4up, Tendsto y atTop (𝓝 (ψ z)) ∧ Tendsto x atTop (𝓝 z) ∧
      ∀ᶠ n in atTop, ∀ᵐ ρ ∂process,
        observe (δ n) (e n) (y n) (Intrinsic.field n (W n) (A n) ρ) =
        observe (δ n) (e n) (x n) (Intrinsic.field n (W n) (A n) (σ n ρ))

theorem Symmetric.transfer {ψ : C(R4up,R4up)} (h : Symmetric W A ψ)
    (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) :
    MeasurePreserving (fun F : Passage => F.comp ψ) (ν : Measure Passage) ν := by
  obtain ⟨δ,e,σ,hd,he,hs,hm⟩ := h
  apply law_ext ψ
  intro m z
  choose y x hy hx heq using fun i => hm (z i)
  have h₁ := moving hf (hd.comp hk) (he.comp hk) (z := ψ ∘ z)
    (y := fun j i => y i (k j)) (fun i => (hy i).comp hk)
  have h₂ := moving hf (hd.comp hk) (he.comp hk) (z := z)
    (y := fun j i => x i (k j)) (fun i => (hx i).comp hk)
  apply tendsto_nhds_unique (h₁.congr' _) h₂
  filter_upwards [hk.eventually (eventually_all.mpr heq)] with j hj
  exact marginal_eq (hs (k j)) hj

end Laws

end
end KPZ.Geodesics
