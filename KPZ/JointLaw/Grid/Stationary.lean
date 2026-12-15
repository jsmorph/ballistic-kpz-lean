module

public import KPZ.JointLaw.Grid.Center
public import KPZ.Horizon.Theorem

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

open KPZDirectedLandscape Intrinsic Geodesics Comparison.Endpoint

variable {x y h c D B Δ : ℝ} {f g F H K U V : Line}

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {L R : Ω → Line} {Q : FieldLaw}

def centerError (a t u : ℝ) (n : ℕ) :=
  testError a t u n + 12*exp 1*exp (-u)

theorem pair_bound (hb : Brownian.Law σ 2) (hs : Flat.Growth σ)
    (hpq : p < q) (hΔ : 0 < Δ) (hd : q-p ≤ d) (ha : 0 < a) (ht : 0 < t)
    (hu : 1 ≤ u) (hδ : 2*(2*(√Δ*u)) ≤ a) (hh : d*√t*u ≤ 1)
    (hn : Right.clock a 2 n ≤ t) (hL : MeasurePreserving L ν σ)
    (hR : MeasurePreserving R ν σ) (z : ℝ) :
    Except ((σ.prod σ : Measure (Line × Line)).prod ν) (centerError a t u n)
      (fun w => regular p z Δ (2*(√Δ*u)) a d t (Horizon.pair p q w.1) (L w.2) (R w.2)) := by
  let μ := ((σ.prod σ : Measure (Line × Line)).prod ν)
  have h₁ : MeasurePreserving (fun w : (Line × Line) × Ω => w.1.1) μ σ :=
    measurePreserving_fst.comp measurePreserving_fst
  have h₂ : MeasurePreserving (fun w : (Line × Line) × Ω => w.1.2) μ σ :=
    measurePreserving_snd.comp measurePreserving_fst
  have h₃ : MeasurePreserving (fun w : (Line × Line) × Ω => R w.2) μ σ :=
    hR.comp measurePreserving_snd
  have he : Except μ (testError a t u n) (fun w => w ∉ conditions a d z t L R) := by
    unfold Comparison.Endpoint.Except
    simp only [not_not,ofPred_mem_eq]
    exact conditions_bound hb ha z ht hu (by linarith) hh hn hL hR
  have hQ := quiet_bound hb u z hΔ
  apply ((he.and ((hQ.pull h₁).and ((hQ.pull h₂).and (hQ.pull h₃)))).mono
    (le_of_eq (by unfold centerError;ring))).eventually
  filter_upwards [h₁.quasiMeasurePreserving.ae hs,h₂.quasiMeasurePreserving.ae hs]
    with w hf hg hw
  exact pair_regular hpq hd hΔ hδ hf hg hw.2.1 hw.2.2.1 hw.2.2.2 hw.1

theorem center (hq : Normalized σ Q) (hs : Flat.Growth σ) (hQ : Reference.Approximation Q)
    (hpq : p < q) (hΔ : 0 < Δ) (hd : q-p ≤ d) (ha : 0 < a) (ht : 0 < t)
    (hu : 1 ≤ u) (hδ : 2*(2*(√Δ*u)) ≤ a) (hh : d*√t*u ≤ 1)
    (hn : Right.clock a 2 n ≤ t) (hL : MeasurePreserving L ν σ)
    (hR : MeasurePreserving R ν σ) (τ : Time) (z : ℝ) :
    Except (((σ.prod σ).prod Q : Measure Horizon.Source).prod ν) (centerError a t u n)
      (fun w => regular p z Δ (2*(√Δ*u)) a d t (Horizon.advance τ p q w.1) (L w.2) (R w.2)) := by
  let G := fun w => (L w,R w)
  have hG : Measurable G := hL.measurable.prodMk hR.measurable
  have h₁ := (Horizon.measurable_advance τ p q).prodMap hG
  have h₂ := (Horizon.measurable_pair p q).prodMap hG
  have he : IdentDistrib (Prod.map (Horizon.advance τ p q) G) (Prod.map (Horizon.pair p q) G)
      (((σ.prod σ).prod Q : Measure Horizon.Source).prod ν)
      ((σ.prod σ : Measure (Line × Line)).prod ν) := by
    refine ⟨h₁.aemeasurable,h₂.aemeasurable,?_⟩
    rw [← Measure.map_prod_map _ _ (Horizon.measurable_advance τ p q) hG,
      ← Measure.map_prod_map _ _ (Horizon.measurable_pair p q) hG,
      (Horizon.stationary hq hs hQ hpq τ).map_eq]
  have hm := he.measure_mem_eq (measurable_regular p z Δ (2*(√Δ*u)) a d t).compl
  apply le_trans _ (pair_bound hq.brownian hs hpq hΔ hd ha ht hu hδ hh hn hL hR z)
  exact (congrArg ENNReal.toReal hm).le

end
end KPZ.JointLaw.Branch
