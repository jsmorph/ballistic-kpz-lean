module

public import KPZ.StripMoments.Round
public import KPZ.Barrier.Continuous.Confinement

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Intervals HeightMoments

variable {τ t : ℝ≥0} {n m L : ℕ} {R c e a p q r s : ℝ} {D B : Box}
  {Z : Zone} {ω ν : Sample n} {S U : Set ℤ}

theorem strip_chance (he : (n:ℝ)*τ=t) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hn : (n:ℝ) ≤ t+1) (D : Box) (r : ℝ) (S U : Set ℤ) :
    (grid τ n).real {ω | ¬Crossing D ω S U (r+speed)} ≤
      process.real {ξ | ¬Through D t S U ξ r} := by
  change (grid τ n).real {ω | Crossing D ω S U (r+speed)}ᶜ ≤ _
  rw [← (rows_law n hτ).measureReal_preimage
    (crossing_measurable D S U (r+speed)).compl.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [good t τ,(rows_law n hτ).quasiMeasurePreserving.ae (coherent_ae τ n)]
    with ξ h hc
  exact mt (h.read hc he hτ' hn)

theorem open_chance (he : (n:ℝ)*τ=t) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hn : (n:ℝ) ≤ t+1) (r : ℝ) (S U : Set ℤ) :
    (grid τ n).real {ω | ¬Passage ω S U (r+speed)} ≤
      process.real {ξ | ¬PassageAt t S U ξ r} := by
  change (grid τ n).real {ω | Passage ω S U (r+speed)}ᶜ ≤ _
  rw [← (rows_law n hτ).measureReal_preimage
    (passage_measurable S U (r+speed)).compl.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [good t τ,(rows_law n hτ).quasiMeasurePreserving.ae (coherent_ae τ n)]
    with ξ h hc hω hp
  obtain ⟨D,hp⟩ := hp
  exact hω ⟨D,h.read hc he hτ' hn (D := D) hp⟩

theorem strip_failure (he : (n:ℝ)*τ=t) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (D : Box) (r : ℝ) (S U : Set ℤ) :
    process.real {ξ | r+2*speed < stripValue D t S U ξ} ≤
      (grid τ n).real {ω | BigCost D ω S U r} := by
  have ht : (t:ℝ) ≤ n := he.symm.le.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg n) (by exact_mod_cast hτ' : (τ:ℝ) ≤ 1))
  have hm : MeasurableSet {ω : Sample n | BigCost D ω S U r} :=
    (MeasurableSet.const _).inter (crossing_measurable _ _ _ _).compl
  refine ae_compare hτ hm ?_
  filter_upwards [good t τ] with ξ h hr
  change r + 2 * speed < stripValue D t S U ξ at hr
  refine ⟨?_,?_⟩
  · have hu := (stripValue_le D t S U ξ).trans (mul_le_mul_of_nonneg_left ht speed_pos.le)
    linarith only [hr,hu,speed_pos]
  rintro ⟨P,hp,h₀,h₁,hl⟩
  obtain ⟨p,hi,hf⟩ := h.lift hp n le_rfl
  rw [he] at hi
  exact hr.not_ge (Through.bound ⟨p,⟨_,h₀,_,h₁,hp.1 _ le_rfl,hi⟩,h.round he hτ hτ' hf hl⟩)

theorem outside_le (D : Box) (t : ℝ≥0) (S U : Set ℤ) (ξ : Timeline) :
    clipped t S U ξ ≤ stripValue D t S U ξ := by
  apply le_csInf
  · exact ⟨_,mul_nonneg speed_pos.le t.coe_nonneg,Or.inl le_rfl⟩
  rintro _ ⟨_,hu|hp⟩
  · exact (clipped_le _ _ _ _).trans hu
  exact PassageAt.bound ⟨D,hp⟩

end

end KPZ.Barrier.RealTime
