module

public import KPZ.Mixing.GaussianSum

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles ProbabilityTheory
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped Intrinsic

variable {σ : LineLaw} {z : ℝ}

theorem law_of_characteristic {φ : Line → ℝ} (hφ : Measurable φ)
    (h : NormalCharacteristic σ φ) :
    ∃ v : ℝ≥0, (σ : Measure Line).map φ = gaussianReal 0 v := by
  obtain ⟨v,hv,h⟩ := h
  let V : ℝ≥0 := ⟨v,hv⟩
  refine ⟨V,Measure.ext_of_charFun ?_⟩
  funext t
  rw [charFun_gaussianReal,charFun_apply_real,integral_map hφ.aemeasurable (by fun_prop)]
  apply Eq.trans _ ((h t).trans ?_)
  · apply integral_congr_ae
    exact ae_of_all _ fun f => by simp [phase, mul_comm Complex.I]
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  rw [show (V:ℝ) = v from rfl]
  ring

def vector (z : ℝ) (S : Finset ℝ) (f : Line) := fun x : S => gap z x f

@[fun_prop] theorem measurable_vector (z : ℝ) (S : Finset ℝ) : Measurable (vector z S) :=
  Measurable.of_eval fun _ => measurable_gap _ _

private theorem linear_form (z : ℝ) (S : Finset ℝ) (L : (S → ℝ) →L[ℝ] ℝ) :
    ∃ w : ℝ → ℝ, L ∘ vector z S = combination z S w := by
  classical
  let e (i j : S) : ℝ := if i = j then 1 else 0
  have he (g : S → ℝ) : g = ∑ i : S, g i • e i := by
    ext i
    simp [Finset.sum_apply,e]
  let w := fun x : ℝ => if hx : x ∈ S then L (e ⟨x,hx⟩) else 0
  refine ⟨w,?_⟩
  funext f
  rw [Function.comp_apply,he (vector z S f),map_sum,combination,← S.sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  simp only [w,i.property,dite_eq_left,vector]

theorem vector_gaussian (h : RegularLaw σ) (hm : MeanTest σ) (hl : LimitMixing σ)
    (S : Finset ℝ) (hz : ∀ x ∈ S, z ≤ x) :
    HasGaussianLaw (vector z S) (σ : Measure Line) := by
  refine ⟨(measurable_vector _ _).aemeasurable,isGaussian_of_map_eq_gaussianReal ?_⟩
  intro L
  rw [Measure.map_map L.continuous.measurable (measurable_vector _ _)]
  obtain ⟨w,hw⟩ := linear_form z S L
  exact ⟨0,law_of_characteristic (L.continuous.measurable.comp (measurable_vector _ _))
    (hw.symm ▸ normal_combination h hm hl S hz w)⟩

theorem gaussian_process (h : RegularLaw σ) (hm : MeanTest σ) (hl : LimitMixing σ) :
    IsGaussianProcess (fun x : ℝ => fun f : Line => f x) (σ : Measure Line) := by
  classical
  constructor
  intro S
  let U := insert 0 S
  let hz : U.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  let z := U.min' hz
  have hu : ∀ x ∈ U, z ≤ x := fun x hx => U.min'_le x hx
  let ι : S → U := fun i => ⟨i,Finset.mem_insert_of_mem i.property⟩
  let o : U := ⟨0,Finset.mem_insert_self _ _⟩
  let L : (U → ℝ) →L[ℝ] (S → ℝ) :=
    { toFun := fun p i => p (ι i) - p o
      map_add' := by intros; ext; simp; ring
      map_smul' := by intros; ext; simp; ring }
  apply ((vector_gaussian h hm hl U hu).map L).congr
  filter_upwards [h.pin] with f hf
  funext i
  change gap z i f - gap z 0 f = f i
  rw [gap,gap,hf]
  ring

theorem brownian {ρ : ProbabilityMeasure Equilibrium.Profile}
    {κ : ℕ → ℕ} {A W : Curve} {ν : FieldLaw}
    (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν) (hm : MeanTest σ) :
    ∃ D : ℝ≥0, 0 < D ∧ Brownian.Law σ D := by
  have h := regular hρ hl
  have hD := h.second_pos (by norm_num : (0:ℝ)<1)
  exact ⟨⟨second σ 1,hD.le⟩,NNReal.coe_pos.mp hD,
    gaussian_process h hm (limit_mixing hρ hl),h.mean,hm.cov h⟩

end
end KPZ.Mixing
