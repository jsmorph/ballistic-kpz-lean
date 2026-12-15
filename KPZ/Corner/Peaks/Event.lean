module

public import KPZ.Corner.Peaks
public import KPZ.Corner.Peaks.Time
public import KPZ.Corner.Targets
public import KPZ.Corner.Multiple
public import KPZDirectedLandscape.TASEP.Height.Counts2

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Peaks

open KPZDirectedLandscape.TASEP

open Reference

variable {k r : ℕ} (h : PackedWedge k) (ε t : Positive)

private theorem event (ξ b : Fin r → ℝ)
    (hl : ∀ j, 0 < observationLabel h ε t (ξ j) (b j))
    (hr : ∀ j, (target h ε t (ξ j) (b j)).2 < count h ε)
    (hc : ∀ j, covered (source h ε) (target h ε t (ξ j) (b j))) :
    packedCdf h ε t ξ b = particleProb (config h ε)
      (targets (source h ε) (fun j => target h ε t (ξ j) (b j))) (duration ε t) := by
  let x := fun j => target h ε t (ξ j) (b j)
  have he : {z : Config (count h ε) | ∀ j, packedHeight h ε t z (ξ j) ≤ b j} =
      particleEvent (count h ε) (targets (source h ε) x) := by
    ext z
    rw [Set.mem_ofPred_eq,particle_targets (source h ε) x hr hc]
    refine forall_congr' fun j => ?_
    have hh : ((x j).2:ℤ)+1 = observationLabel h ε t (ξ j) (b j) := by
      have := hl j
      simp only [x,target]
      omega
    dsimp only [x]
    rw [target_diff]
    exact packed_height_le_iff h ε t (ξ j) (b j) z ⟨_,hr j⟩ hh
  let d : ℝ≥0 := ⟨duration ε t,div_nonneg (mul_nonneg (by norm_num) t.property.le)
    (mul_nonneg ε.property.le (Real.sqrt_nonneg _))⟩
  have hd : (duration ε t).toNNReal = d := Subtype.ext (Real.coe_toNNReal _ d.property)
  rw [particleProb,hd,← he]
  rfl

theorem packed_between [NeZero r] (ξ b : Fin r → ℝ)
    (hl : ∀ j, 0 < observationLabel h ε t (ξ j) (b j))
    (hr : ∀ j, (target h ε t (ξ j) (b j)).2 < count h ε)
    (hc : ∀ j, covered (source h ε) (target h ε t (ξ j) (b j))) :
    packedCdf h ε t ξ b = field.real {z | ∀ j i,
      between (source h ε i) (target h ε t (ξ j) (b j)) z ≤ duration ε t} := by
  let x := fun j => target h ε t (ξ j) (b j)
  let p := source h ε
  let u := fun j : ℕ => if hj : j < count h ε then (config h ε).val ⟨j,hj⟩ + j + 1 else 0
  have hu : ∀ w : Cell, w.2 < count h ε → (u w.2 ≤ w.1 ↔ covered p w) := by
    intro w hw
    simpa only [u,dite_eq_left hw,p,covered] using configuration h ε w hw
  have hN : 0 < count h ε := Nat.zero_lt_of_lt (hr 0)
  have hs := particle_solves hN (config h ε) u (fun i => dite_eq_left i.isLt)
  have ht : 0 ≤ duration ε t := div_nonneg (mul_nonneg (by norm_num) t.property.le)
    (mul_nonneg ε.property.le (Real.sqrt_nonneg _))
  rw [event h ε t ξ b hl hr hc,
    hs.unique (arrivals_solves hu) _ (targets_fits p x hu hr) _ ht]
  apply measureReal_congr
  filter_upwards [positive] with z hz
  have hm : ∀ ⦃w v : Cell⦄, (∃ i, p i ≤ w) → w ≤ v → arrivals p w z ≤ arrivals p v z := by
    intro w v hw hv
    rcases hv.eq_or_lt with rfl|hv
    · exact le_rfl
    exact (arrivals_lt hz hw hv).le
  change finish (arrivals p) (targets p x) z ≤ duration ε t ↔
    ∀ j i, between (p i) (x j) z ≤ duration ε t
  rw [finish_targets p x hc hm ht]
  exact forall_congr' fun _ => arrivals_le

end Peaks

end
end KPZ.Corner
