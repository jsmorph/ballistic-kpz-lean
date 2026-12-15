module

public import KPZ.ReferenceSpatial.Tests

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Spatial Comparison.Endpoint
variable {Q : FieldLaw} {τ : Time} {γ : ProbabilityMeasure Realization} {κ : ℕ → ℕ} {ι : Type} [Fintype ι]
variable {lft rgt : ι → ℝ} {L ε δ : ℝ}

structure Joint (γ : ProbabilityMeasure Realization) (P : ProbabilityMeasure (Ensemble ι)) : Prop where
  fst : MeasurePreserving Prod.fst (P : Measure (Ensemble ι)) γ
  snd : MeasurePreserving Prod.snd (P : Measure (Ensemble ι))
    (Measure.pi fun _ => (γ : Measure Realization))

variable {P : ProbabilityMeasure (Ensemble ι)}

theorem Joint.eval (h : Joint γ P) (i : ι) :
    MeasurePreserving (fun w : Ensemble ι => w.2 i) (P : Measure (Ensemble ι)) γ :=
  (measurePreserving_eval (fun _ => (γ : Measure Realization)) i).comp h.snd

theorem Joint.first (h : Joint γ P) (hc : Coupled Q τ γ κ) :
    MeasurePreserving Prod.fst (P.map project : Measure (Family ι)) Q := by
  refine ⟨measurable_fst,?_⟩
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_fst measurable_project]
  exact (hc.landscape.comp h.fst).map_eq

theorem Joint.second (h : Joint γ P) (hc : Coupled Q τ γ κ) :
    MeasurePreserving Prod.snd (P.map project : Measure (Family ι))
      (Measure.pi fun _ => (Q : Measure Passage)) := by
  refine ⟨measurable_snd,?_⟩
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_snd measurable_project]
  exact ((measurePreserving_pi _ _ (f := fun _ => Prod.snd) (fun _ => hc.landscape)).comp
    h.snd).map_eq

def Close (r : Read lft rgt L) (τ : Time) (n : ℕ) (v : Realization) :=
  |discrete τ n r.x r.y v - fieldAt v.2 0 τ.val τ.property r.x r.y| < r.tol

omit [Fintype ι] in
theorem Read.approx (r : Read lft rgt L) {w : Ensemble ι}
    (hm : Match lft rgt L τ n w)
    (hf : Close r τ n w.1) (hg : Close r τ n (w.2 r.i)) :
    r.agrees τ (project w) := by
  unfold Close at hf hg
  rw [hm r.i r.x r.start r.y r.terminal] at hf
  rw [agrees,project]
  exact abs_le.mpr ⟨by linarith only [(abs_lt.mp hf).2,(abs_lt.mp hg).1],
    by linarith only [(abs_lt.mp hf).1,(abs_lt.mp hg).2]⟩

theorem finite_reads (hc : Coupled Q τ γ κ) (s : Finset (Read lft rgt L)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ P : ProbabilityMeasure (Ensemble ι), Joint γ P →
      Except (P : Measure (Ensemble ι)) δ (Match lft rgt L τ (κ n)) →
      Except (P.map project : Measure (Family ι)) (δ+ε)
        (fun v => ∀ r ∈ s, r.agrees τ v) := by
  let d := ε/(2*(s.card+1))
  have hd : 0 < d := by unfold d;positivity
  have ht : ∀ᶠ n in atTop, ∀ r ∈ s, Except (γ : Measure Realization) d (Close r τ (κ n)) :=
    (eventually_all_finset s).mpr fun r _ => discrete_convergence hc r.x r.y r.pos hd
  filter_upwards [ht] with n hn P hp hm
  have h₁ := all_except (μ := (P : Measure (Ensemble ι))) (C := d+d)
    (P := fun (r : Read lft rgt L) (w : Ensemble ι) =>
      Close r τ (κ n) w.1 ∧ Close r τ (κ n) (w.2 r.i))
    (S := s) (fun r hr => ((hn r hr).pull hp.fst).and ((hn r hr).pull (hp.eval r.i)))
  have h₂ : s.card*(d+d) ≤ ε := by
    have he : 2*(s.card+1:ℝ)*d = ε := mul_div_cancel₀ _ (by positivity)
    linarith only [hd,he]
  have hu : IsClosed {v : Family ι | ∀ r ∈ s, r.agrees τ v} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun _ => r.closed τ
  have hu' : MeasurableSet {v : Family ι | ¬∀ r ∈ s, r.agrees τ v} := hu.measurableSet.compl
  rw [Comparison.Endpoint.Except,measureReal_def,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_project hu']
  have he := ((hm.and (h₁.mono h₂)).imp (Q := fun w => ∀ r ∈ s, r.agrees τ (project w))
    (fun _ hw r hr => r.approx hw.1 (hw.2 r hr).1 (hw.2 r hr).2))
  rw [Comparison.Endpoint.Except,measureReal_def] at he
  exact he

end
end KPZ.ReferenceSpatial
