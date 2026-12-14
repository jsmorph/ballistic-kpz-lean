module

public import KPZ.TiltMoment

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter Topology
open scoped NNReal
noncomputable section

theorem tiltBest_flip (p : ℝ) (r : History) (x : ℤ) :
    tiltBest (-p) (r.map (Equiv.neg ℤ)) (-x) = tiltBest p r x := by
  have h (p : ℝ) (r : History) (x : ℤ) :
      tiltBest p r x ≤ tiltBest (-p) (r.map (Equiv.neg ℤ)) (-x) := by
    obtain ⟨w,hw,e⟩ := tiltBest_attained p r x
    rw [e]
    apply le_trans _ (hw.flip.le_tiltBest (-p))
    have he : disp (w.map Move.flip) = -disp w := by simpa [disp] using endpoint_flip 0 w
    simp [tiltScore,score_flip,he]
  refine le_antisymm ?_ (h _ _ _)
  have he : (Equiv.neg ℤ) ∘ (Equiv.neg ℤ) = id := by ext; simp
  simpa only [List.map_map,he,List.map_id,neg_neg] using h (-p) (r.map (Equiv.neg ℤ)) (-x)

theorem tilted_flip (p : ℝ) (ω : Slice) (x : ℤ) :
    tilted (-p) (-x) (relabel (Equiv.neg ℤ) ω) = tilted p x ω := by
  unfold tilted relabel
  have h : (Equiv.neg ℤ).symm = Equiv.neg ℤ := rfl
  simp_rw [h,tiltBest_flip]
  exact (boxes (Equiv.neg ℤ)).iSup_comp (g := fun B => tiltBest p (ω B) x)

theorem tilted_even (t : ℝ≥0) (p : ℝ) :
    (clocks t).map (tilted (-p) 0) = (clocks t).map (tilted p 0) := by
  have he : tilted p 0 = tilted (-p) 0 ∘ relabel (Equiv.neg ℤ) := by
    funext ω
    simpa using (tilted_flip p ω 0).symm
  rw [he,← Measure.map_map (measurable_tilted _ _) (relabel_clocks _ t).measurable,
    (relabel_clocks _ t).map_eq]

theorem tilted_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0,
      (∫ ω, exp (log (7/5) * tilted (-1) 0 ω) ∂clocks t) =
        (∫ ω, exp (log (7/5) * tilted 1 0 ω) ∂clocks t) ∧
      (∫ ω, exp (log (7/5) * tilted 1 0 ω) ∂clocks t) ≤ C * exp (247/250*t) := by
  obtain ⟨m⟩ := Tilt.tilt_bound
  refine ⟨m.b Tilt.initial,Nat.cast_pos.mpr (m.positive _ m.start),fun t =>
    ⟨?_,m.exponential t⟩⟩
  have hf : Measurable (fun x : ℝ => exp (log (7/5) * x)) := by fun_prop
  rw [← integral_map (measurable_tilted (-1) 0).aemeasurable hf.aestronglyMeasurable,
    tilted_even,integral_map (measurable_tilted _ _).aemeasurable hf.aestronglyMeasurable]

end
end KPZ
