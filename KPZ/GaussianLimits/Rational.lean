module

public import KPZ.TiltLaw.Current
public import KPZ.Response.Asymptotic

@[expose] public section

namespace KPZ.GaussianLimits

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Profiles KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Equilibrium.Profile} {κ : ℕ → ℕ} {A W : Curve}
  {σ : LineLaw} {ν : FieldLaw} {D V : ℝ≥0}

abbrev Values := Response.Line × Response.Line

def readField (F : Intrinsic.Passage) (x : ℚ) := fieldAt F 0 1 zero_lt_one x 0

def readLine (f : Line) (x : ℚ) := f x

def read (w : Pair) : Values := (readField w.2,readLine w.1)

@[fun_prop] theorem measurable_readField : Measurable readField := by
  apply measurable_pi_iff.mpr
  intro x
  exact (continuous_eval_const _).measurable

@[fun_prop] theorem measurable_readLine : Measurable readLine := by
  apply measurable_pi_iff.mpr
  intro x
  exact (continuous_eval_const _).measurable

@[fun_prop] theorem measurable_read : Measurable read :=
  (measurable_readField.comp measurable_snd).prodMk (measurable_readLine.comp measurable_fst)

def limit (σ : LineLaw) (ν : FieldLaw) : ProbabilityMeasure Values :=
  (ν.map readField).prod (σ.map readLine)

theorem read_law (σ : LineLaw) (ν : FieldLaw) :
    MeasurePreserving read (σ.prod ν : Measure Pair) (limit σ ν) := by
  simp only [limit,ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_map]
  exact (MeasurePreserving.prod ⟨measurable_readField,rfl⟩
    ⟨measurable_readLine,rfl⟩).comp Measure.measurePreserving_swap

theorem independent (σ : LineLaw) (ν : FieldLaw) :
    IndepFun Prod.fst Prod.snd (limit σ ν : Measure Values) := by
  rw [limit,ProbabilityMeasure.toMeasure_prod]
  exact indepFun_prod measurable_id measurable_id

theorem brownian (h : Brownian.Law σ D) (ν : FieldLaw) :
    Response.Brownian (limit σ ν : Measure Values) Prod.snd D := by
  have hm (q : ℚ) : Measurable (fun x : Values => x.2 q) := (measurable_pi_apply q).comp measurable_snd
  rw [← (read_law σ ν).map_eq,ProbabilityMeasure.toMeasure_prod]
  refine ⟨measurable_snd,⟨fun I => ?_⟩,fun x => ?_,fun x y => ?_⟩
  · have hm' : Measurable (fun x : Values => I.restrict (fun i => x.2 i)) :=
      measurable_pi_iff.mpr fun i => hm i
    refine ⟨hm'.aemeasurable,?_⟩
    rw [Measure.map_map hm' measurable_read]
    have hG := (h.gaussian.comp_right (Rat.cast : ℚ → ℝ)).hasGaussianLaw I
    let X := fun f : Line => I.restrict (fun i : ℚ => f i)
    have hX : Measurable X := measurable_pi_iff.mpr fun _ => (continuous_eval_const _).measurable
    change IsGaussian (Measure.map (X ∘ Prod.fst) _)
    rw [← Measure.map_map hX measurable_fst,measurePreserving_fst.map_eq]
    exact hG.isGaussian_map
  · rw [integral_map measurable_read.aemeasurable (hm x).aestronglyMeasurable]
    exact (integral_preserving measurePreserving_fst
      (show Measurable (fun f : Line => f x) from (continuous_eval_const _).measurable)).trans
      (h.centered x)
  · rw [covariance_map (hm x).aestronglyMeasurable (hm y).aestronglyMeasurable
      measurable_read.aemeasurable]
    have hx : Measurable (fun f : Line => f x) := (continuous_eval_const _).measurable
    have hy : Measurable (fun f : Line => f y) := (continuous_eval_const _).measurable
    exact (covariance_map hx.aestronglyMeasurable hy.aestronglyMeasurable
      measurable_fst.aemeasurable).symm.trans (by rw [measurePreserving_fst.map_eq,h.cov])

open Drift

def total : Values → Response.Line := Prod.fst + Prod.snd

@[fun_prop] theorem measurable_total : Measurable total := measurable_fst.add measurable_snd

theorem current_eq {w : Pair} {p : ℝ} (hl : localized unitTime (addDrift (linearDrift p) w)) :
    BddAbove (Set.range fun z => total (read w) z + Response.drift p z) ∧
      Response.currentAt (total (read w)) (Response.drift p) =
        Profiles.evolve unitTime (addDrift (linearDrift p) w) 0 := by
  let v := addDrift (linearDrift p) w
  have he (z : ℚ) : total (read w) z + Response.drift p z = offer unitTime v 0 z := by
    change (readField w.2 z + w.1 z) + p*z = (w.1 z + p*z) + readField w.2 z
    ring
  have hmax := hl.maximizes 0
  simp only [Response.currentAt,he]
  have hb : BddAbove (Set.range fun z : ℚ => offer unitTime v 0 z) := by
    refine ⟨Profiles.evolve unitTime v 0,?_⟩
    rintro _ ⟨z,rfl⟩
    exact hmax.2 ⟨z,rfl⟩
  refine ⟨hb,le_antisymm (ciSup_le fun z => hmax.2 ⟨z,rfl⟩) ?_⟩
  obtain ⟨x,hx⟩ := hmax.1
  rw [← hx]
  have hcont : Continuous (offer unitTime v 0) :=
    continuous_offer continuous_const continuous_const continuous_const continuous_id
  exact Rat.denseRange_cast.induction_on (p := fun a =>
    offer unitTime v 0 a ≤ ⨆ z : ℚ, offer unitTime v 0 z) x
      (isClosed_le hcont continuous_const) (fun z => le_ciSup hb z)

theorem gain_eq (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν) (p : ℝ) :
    (fun w => Response.currentAt (total (read w)) (Response.drift p)) =ᵐ[(σ.prod ν : Measure Pair)]
      gain unitTime (linearDrift p) 0 := by
  have ht := Drift.optimized hρ hl
  rw [ProbabilityMeasure.toMeasure_prod] at ht ⊢
  filter_upwards [ht,Measure.quasiMeasurePreserving_fst.ae (pinned hρ hl)] with w hw h0
  have hg := current_eq (hw unitTime (linearDrift p)
    (linearDrift_lipschitz (A := ‖p‖₊) (by simp)))
  simp only [gain,hg.2,linearDrift_apply,mul_zero,h0,add_zero,sub_zero]

end
end KPZ.GaussianLimits
