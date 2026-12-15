module

public import KPZ.Response.Unfavorable.Trap

@[expose] public section

namespace KPZ.Response.Unfavorable

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Force
noncomputable section

variable {ω : Slice} {t : ℝ≥0} {J B : Box} {x : ℤ} {H D a L : ℝ}

/-- All paths from the starting set score strictly below the threshold.
Testing paths inside their own boxes makes this a decreasing event on slices. -/
def suppressed (J : Box) (L : ℝ) : Set Slice := {ω | ∀ B, ω B ∈ low J B L}

theorem measurable_suppressed (J : Box) (L : ℝ) : MeasurableSet (suppressed J L) := by
  simp only [suppressed,Set.ofPred_forall]
  exact MeasurableSet.iInter fun B =>
    (MeasurableSet.of_discrete (s := low J B L)).preimage (measurable_pi_apply B)

theorem suppressed_down {η : Slice} (h : ∀ B, (ω B).Sublist (η B)) (hg : η ∈ suppressed J L) :
    ω ∈ suppressed J L := fun B => low_down _ _ _ (h B) (hg B)

theorem suppressed_iff (hc : Consistent ω) :
    ω ∈ suppressed J L ↔ ∀ x ∈ J, ∀ w, Segment ω x w → (score w:ℝ) < L := by
  constructor
  · intro h x hx w hw
    let B := window 0 (w.length+x.natAbs)
    have hi : inside B x w := inside.of_length (by
      intro y hy
      rw [mem_window] at hy
      rw [mem_window]
      omega)
    exact h B x hx w (hw.at_box hc hi) hi
  exact fun h _ x hx w hw hi => h x hx w (hi.segment hc hw)

theorem exhaustion (h : ∀ B : Box, a ≤ (historyLaw B t).real (low J B L)) :
    a ≤ (clocks t).real (suppressed J L) := by
  let S := fun B : Box => {ω : Slice | ∀ C ⊆ B, ω C ∈ low J C L}
  have hm (B : Box) : MeasurableSet (S B) := by
    simp only [S,Set.ofPred_forall]
    exact MeasurableSet.iInter fun C => MeasurableSet.iInter fun _ =>
      (MeasurableSet.of_discrete (s := low J C L)).preimage (measurable_pi_apply C)
  have hd : Antitone S := fun _ _ h _ hs C hc => hs C (hc.trans h)
  have he : suppressed J L = ⋂ B, S B := by
    ext ω
    rw [Set.mem_iInter]
    exact ⟨fun h _ C _ => h C,fun h B => h B B le_rfl⟩
  have hl := tendsto_measure_iInter_atTop (μ := clocks t) (fun B => (hm B).nullMeasurableSet)
    hd ⟨∅,measure_ne_top _ _⟩
  rw [he]
  apply ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hl)
  filter_upwards with B
  apply (h B).trans
  rw [← (clocks_in t B).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [clocks_consistent t] with ω hc
  intro hp C hC x hx w hw hi
  exact hp x hx w (hi.expand (by rwa [hc C B hC]))
    (inside.of_visits fun _ hy => hC (hy.mem hi))

private theorem shift_inside (z : ℤ) {w : List Move} (h : inside B x w) :
    inside ((boxes (Equiv.addRight z)).symm B) (x + -z) w := by
  apply inside.of_visits
  rintro y ⟨v,u,rfl,rfl⟩
  rw [endpoint_shift]
  exact Finset.mem_map_of_mem (Equiv.addRight z).symm.toEmbedding h.cut

theorem shift_suppressed (z : ℤ) (r : ℕ) (L : ℝ) (t : ℝ≥0) :
    (clocks t).real (suppressed (window 0 r) L) ≤ (clocks t).real (suppressed (window z r) L) := by
  rw [← (relabel_clocks (Equiv.addRight z) t).measureReal_preimage
    (measurable_suppressed _ _).nullMeasurableSet]
  refine measureReal_mono ?_
  intro ω h B x hx w hw hi
  let C := (boxes (Equiv.addRight z)).symm B
  have hx' : x + -z ∈ window 0 r := by simpa [← sub_eq_add_neg] using hx
  refine h C _ hx' w ?_ (shift_inside z hi)
  rw [relabel,show boxes (Equiv.addRight z) C = B from Equiv.apply_symm_apply _ _]
  exact hw.shift (-z)

theorem local_loss (ha : AngularContraction) (hg : BetaGrowth) (hu : BetaUpperGrowth)
    (hk : LocalKernel 0.99) (hD : 0 < D) (hH : 0 < H) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ r : ℕ, (r:ℝ) ≤ D*spatialWidth t → ∀ z : ℤ,
      a ≤ (clocks t).real (suppressed (window z r) (speed*t - H*beta t)) := by
  obtain ⟨a,hp,h⟩ := finite_loss ha hg hu hk hD hH
  refine ⟨a,hp,?_⟩
  filter_upwards [h] with t he r hr z
  have hJ : Compact t D (window 0 r) := by
    intro x hx
    rw [← cast_abs_int]
    exact (Nat.cast_le.mpr (by simpa using hx)).trans hr
  exact (exhaustion (he _ hJ (by simp))).trans (shift_suppressed _ _ _ _)

end
end KPZ.Response.Unfavorable
