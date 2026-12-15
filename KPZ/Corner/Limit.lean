module

public import KPZ.Corner.Cdf
public import KPZ.Corner.Limits
public import KPZ.Flat.Rows
public import KPZDirectedLandscape.KPZFixedPoint.Threshold.Continuity

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ReferenceCompact KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint
open Intrinsic Profiles

variable {r : ℕ} {Q : FieldLaw} {κ : ℕ → ℕ} {γ : ProbabilityMeasure Draw}

theorem joint_cdf (h : Joint κ Q γ) (t : Time) (ξ : Fin r → ℝ) (hξ : StrictMono ξ)
    (b : Fin r → ℝ) :
    (γ : Measure Draw).real {w | ∀ i, Flat.row t w.2 (ξ i) ≤ b i} =
      mqrCdf (singleWedge 0 0) t ξ hξ b := by
  let X := fun i (w : Draw) => Flat.row t w.2 (ξ i)
  let Y := fun (b : Fin r → ℝ) j i (w : Draw) =>
    centered t (ξ i) (b i) (κ j) (w.1 (κ j))
  let d := fun (b : Fin r → ℝ) j i => threshold t (ξ i) (b i) (κ j)
  refine cdf_limit (P := (γ : Measure Draw)) (X := X) (Y := Y) (d := d)
    (continuous_mqrCdf_thresholds _ _ _ _) ?_ ?_ ?_ ?_ ?_ b
  · intro i
    exact ((continuous_eval_const (F := Line) (ξ i)).comp ((Flat.continuous_row t).comp continuous_snd)).measurable
  · intro b j i
    exact (continuous_centered _ _ _ _).measurable.comp (h.lattice _).measurable
  · intro b i
    simp only [X,Flat.row_apply]
    exact moving (m := fun n => idxM (mesh n) t (ξ i) (b i))
      (k := fun n => idxK (mesh n) t (ξ i) (b i)) h t.property (scaled_space t (ξ i) (b i)) (scaled_time t (ξ i) (b i))
  · intro b i
    exact (scaled_threshold t (ξ i) (b i)).comp h.diverges
  intro b
  refine ((cdf t ξ hξ b).comp h.diverges).congr fun j => ?_
  have he : MeasurableSet {z : Reference.Environment | ∀ i, centered t (ξ i) (b i) (κ j) z ≤
      threshold t (ξ i) (b i) (κ j)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (continuous_centered _ _ _ _).measurable measurable_const
  exact ((h.lattice (κ j)).measureReal_preimage he.nullMeasurableSet).symm

theorem row_cdf (h : Converges κ Q) (hκ : StrictMono κ) (t : Time)
    (ξ : Fin r → ℝ) (hξ : StrictMono ξ) (b : Fin r → ℝ) :
    (Q.map (Flat.row t) : Measure Line).real {f | ∀ i, f (ξ i) ≤ b i} =
      mqrCdf (singleWedge 0 0) t ξ hξ b := by
  obtain ⟨γ,hγ⟩ := h.joint hκ
  have hp : MeasurePreserving (Flat.row t) (Q : Measure Passage) (Q.map (Flat.row t)) :=
    ⟨(Flat.continuous_row t).measurable,rfl⟩
  have he : MeasurableSet {f : Line | ∀ i, f (ξ i) ≤ b i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (continuous_eval_const (F := Line) (ξ i)).measurable measurable_const
  rw [← (hp.comp hγ.landscape).measureReal_preimage he.nullMeasurableSet]
  exact joint_cdf hγ t ξ hξ b

theorem profile_cdf (t : Time) (ν : LineLaw)
    (hl : Tendsto (fun n => (ReferenceCompact.law n).map (Flat.fromPoint t 0 0))
      atTop (𝓝 ν)) (ξ : Fin r → ℝ) (hξ : StrictMono ξ) (b : Fin r → ℝ) :
    (ν : Measure Line).real {f | ∀ i, f (ξ i) ≤ b i} =
      mqrCdf (singleWedge 0 0) t ξ hξ b := by
  obtain ⟨P,k,hk,hP⟩ := ReferenceCompact.subsequence
  have he : Flat.fromPoint t 0 0 = Flat.row t := by
    funext F
    ext y
    simp [Flat.fromPoint_apply,Flat.row_apply]
  rw [he] at hl
  have hp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP.2
    (Flat.continuous_row t)
  rw [tendsto_nhds_unique (hl.comp hk.tendsto_atTop) hp]
  exact row_cdf hP hk t ξ hξ b

end
end KPZ.Corner
