module

public import KPZ.Spatial.Layer
public import KPZ.Spatial.Compact
public import KPZ.Spatial.Cover

@[expose] public section

namespace KPZ.Spatial

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open Drift Intrinsic
variable {σ : LineLaw} {ν : FieldLaw} {τ : Time} {ι : Type} [Fintype ι]
open Intervals Fields Calibration
variable {n : ℕ} {w α K A q C p u M R : ℝ} {a b : ι → ℝ}

private theorem measurable_disagree (a b : ι → ℝ) (L : ℝ) (τ : Time) :
    MeasurableSet {v | ¬Agree a b L τ v} :=
  ((agree_closed a b L).preimage (continuous_const.prodMk continuous_id)).measurableSet.compl

theorem finite (hn : 0 < n) (hk : 0 < steps n τ)
    (hs : Size w K τ (steps n τ)) (hA : 1 ≤ A) (hq : 1 ≤ q)
    (hC : 1 ≤ C) (hp : 1 ≤ p) (hu : 1 ≤ u) (hM : 1 ≤ M)
    (hR : K*(C+1)*u^p ≤ R) (hab : ∀ i, a i ≤ b i)
    (hb : ∀ i, b i ≤ a i + M*canonicalWidth τ) (hd : Separated τ R a b)
    (h : ∀ z : ℤ, Except (clocks (steps n τ)) (C*exp (-u))
      (CapturedAt (steps n τ) ((A*K+1)*u^q) (C*u^p) z)) (α : ℝ) :
    ∃ P : ProbabilityMeasure (Family ι),
      MeasurePreserving Prod.fst (P : Measure (Family ι)) (layerLaw n w α) ∧
      MeasurePreserving Prod.snd (P : Measure (Family ι))
        (Measure.pi fun _ => (layerLaw n w α : Measure Passage)) ∧
      Except (P : Measure (Family ι)) (8*K*C * Fintype.card ι * (M+1) * exp (-u))
        (Agree a b (A*u^q*canonicalWidth τ) (stepTime n τ)) := by
  let s := (steps n τ : ℝ≥0)
  let B := fun i => sites w τ R (a i) (b i)
  obtain ⟨P,h₁,h₂,he⟩ := match_clocks s B (hd.sites hs.pos)
  have hF := layer_law n w α
  refine ⟨P.map (family (layer n w α)),family_fst hF h₁,family_snd hF h₂,?_⟩
  have hm := measurable_family (ι := ι) hF.measurable
  rw [ProbabilityMeasure.toMeasure_map,Comparison.Endpoint.Except,measureReal_def,
    Measure.map_apply hm (measurable_disagree _ _ _ _)]
  have hf : MeasurePreserving (fun t : Timelines ι => history s t.1)
      (P : Measure (Timelines ι)) (clocks s) := (past_clock s).comp h₁
  have hg (i : ι) : MeasurePreserving (fun t : Timelines ι => history s (t.2 i))
      (P : Measure (Timelines ι)) (clocks s) :=
    (past_clock s).comp ((measurePreserving_eval (fun _ => process) i).comp h₂)
  have hk' := hs.factor
  have h₀ := zero_lt_one.trans_le hC
  have hc : 0 ≤ C*exp (-u)+C*exp (-u) := by positivity
  have ht (i : ι) := cover (canonicalWidth_pos τ) (show 1 ≤ 4*K by linarith only [hk'])
    hM (hab i) (hb i) hc (fun z _ => ((h ⌊w*z⌋).pull hf).and ((h ⌊w*z⌋).pull (hg i)))
  have ha := (simultaneous ht).mono
    (d := 8*K*C*Fintype.card ι*(M+1)*exp (-u)) (le_of_eq (by ring))
  refine ha.eventually (Q := fun t => Agree a b (A*u^q*canonicalWidth τ) (stepTime n τ)
    (family (layer n w α) t)) ?_
  filter_upwards [he] with t ht hg i y hy x hx
  obtain ⟨z,hz,hy',h₃,h₄⟩ := hg i y hy
  exact layer_eq hn hk hs (zero_le_one.trans hA) hq hC hp hu hR hz hy' hx h₃ h₄ (ht i) α

end
end KPZ.Spatial
