module

public import KPZ.Barrier.Mean
public import KPZ.Road.Lift

@[expose] public section

namespace KPZ.RoadUpper

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Real Barrier
open scoped Witness

variable {α r s t p q : ℝ} {i j n h H R : ℕ} {x y z : ℤ} {ω : Sample n} {D : Box}

variable {Λ m : ℕ}

def residue (n : ℕ) (x : ℤ) (r : History) :=
  capped n (fun u => KPZ.Short.reaches 0 x (speed*n-u) r)

theorem residue_le_strip (ω : Sample n) (D : Box) (x : ℤ) :
    residue n x (slab 0 n ω D) ≤ stripCost D {0} {x} ω := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  have hh := crossing_of_cost_lt hr (hr'.le.trans (capped_upper _ _))
  have hn := hh.nonneg
  obtain ⟨P,hp,hx,hy,hl⟩ := hh
  rw [Set.mem_singleton_iff] at hx hy
  obtain ⟨k,hk,he⟩ := hp.leg (Nat.zero_le n) le_rfl
  rw [hx,hy] at hk
  rw [span,Nat.cast_zero,sub_zero] at he
  exact hr'.not_ge (capped_le hn (.inr
    (show KPZ.Short.reaches _ _ _ _ from ⟨k,hk,sub_le_comm.mp (he.ge.trans (hl 0 n le_rfl (Nat.zero_le _) le_rfl))⟩)))

theorem residue_integrable (n : ℕ) (x : ℤ) (D : Box) :
    Integrable (residue n x) (historyLaw D n) := by
  apply (integrable_const (speed*n)).mono' Measurable.of_discrete.aestronglyMeasurable
  filter_upwards with r
  rw [Real.norm_of_nonneg (show 0 ≤ residue n x r from capped_nonneg _ _)]
  exact capped_upper _ _

theorem residue_mean (n : ℕ) (x : ℤ) (D : Box) :
    (∫ r, residue n x r ∂historyLaw D n) ≤
      (∫ ω, stripCost D {0} {x} ω ∂grid 1 n) := by
  have hm : MeasurePreserving (slab 0 n) (grid 1 n) (clocks n) :=
    by simpa using slab_law (Nat.zero_le n) le_rfl
  have h := (clocks_in n D).comp hm
  rw [← integral_preserving h Measurable.of_discrete]
  refine integral_mono (h.integrable_comp_of_integrable (residue_integrable _ _ _))
    ?_ (fun ω => residue_le_strip ω _ _)
  apply (integrable_const (speed*n)).mono'
    (stripCost_measurable _ _ _).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_of_nonneg (show 0 ≤ stripCost D {0} {x} ω from capped_nonneg _ _)]
  exact capped_upper _ _

theorem bridge_good (Λ n : ℕ) {ω : Sample m} (hc : Coherent ω)
    (hl : ∀ a ∈ slices ω (window 0 R), a.length ≤ 1) (hx : x.natAbs ≤ R)
    (hr : passageScore 0 x (collapse ω) ≠ ⊥) :
    speed*n - Road.bridgeGain Λ (Penalty.layers ω) (R+1) x ≤
      residue n x (collapse ω (window 0 R)) := by
  have h₀ : Leg (collapse ω (window 0 R)) 0 x 0 := by
    rw [window]
    exact leg_of_clip (collapse_consistent hc) (by simp)
      (by rw [Finset.mem_Icc]; omega) hr
  have h₁ := Road.bridge_of_reaches Λ hc hl
    (show KPZ.Short.reaches 0 x 0 (slices ω (window 0 R)).flatten from ⟨0,h₀,by simp⟩)
  unfold residue capped
  refine le_csInf ⟨_,mul_nonneg speed_pos.le (Nat.cast_nonneg _),Or.inl le_rfl⟩ ?_
  rintro r ⟨_,hr|hr⟩
  · linarith only [h₁,hr]
  exact sub_le_comm.mp (Road.bridge_of_reaches Λ hc hl hr)

end
end KPZ.RoadUpper
