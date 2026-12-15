module

public import KPZ.Centered.Decay
public import KPZ.PressureBlocks.Offers

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields PressureBlocks Barrier Real
open scoped Witness

variable {n : ℕ} {z a b : ℝ} {S U : Set ℤ} {t : ℝ≥0}

private theorem direct_bound {D : Box} (hz : 0 ≤ z) (a : ℝ)
    (h : meanFixed D n z S U ≤ factor b) :
    law D n (direct S U a) ≤ factor (b+z*a) := by
  have hh : factor (-(z*a)) * law D n (direct S U a) ≤ meanFixed D n z S U := by
    rw [← lintegral_indicator_const (μ := law D n) (s := direct S U a)
      MeasurableSet.of_discrete]
    apply lintegral_mono
    intro r
    by_cases hr : r ∈ direct S U a
    · rw [Set.indicator_of_mem hr]
      obtain ⟨x,hx,y,hy,k,hl,hk⟩ := hr
      apply le_trans _ (leg_fixed z hx hy hl)
      apply factor_mono
      linarith only [mul_le_mul_of_nonneg_left hk.le hz]
    rw [Set.indicator_of_notMem hr]
    exact bot_le
  calc
    _ = factor (z*a)*(factor (-(z*a)) * law D n (direct S U a)) := by
      rw [← mul_assoc,← factor_add,add_neg_cancel,factor_zero,one_mul]
    _ ≤ factor (z*a)*factor b := mul_le_mul_right (hh.trans h) _
    _ = _ := by rw [← factor_add,add_comm]

theorem offer_bound (hz : 0 ≤ z) (a : ℝ)
    (h : ∀ D, meanFixed D n z S U ≤ factor b) :
    clocks n (offers n S U a) ≤ factor (b+z*a) := by
  let G (D : Box) := {ω : Sample n | Coherent ω ∧ slices ω D ∈ direct S U a}
  have hm : Monotone G := by
    intro D E hDE ω hw
    obtain ⟨hc,x,hx,y,hy,k,hl,hk⟩ := hw
    refine ⟨hc,x,hx,y,hy,k,hl.mono ((collapse_consistent hc).sublist hDE),?_⟩
    rwa [slices_length,← slices_length ω D]
  have hg : MeasurePreserving (collapse (n := n)) (grid 1 n) (clocks n) := by
    simpa using collapse_grid 1 n
  rw [← hg.measure_preimage (offers_measurable _ _ _ _).nullMeasurableSet]
  apply le_trans (b := grid 1 n (⋃ D : Box, G D))
  · apply measure_mono_ae
    filter_upwards [coherent_ae 1 n] with ω hc hω
    obtain ⟨x,hx,y,hy,D,k,hl,hk⟩ := hω
    exact Set.mem_iUnion.mpr ⟨D,hc,x,hx,y,hy,k,hl,by rwa [slices_length,← NNReal.coe_natCast]⟩
  rw [hm.measure_iUnion]
  apply iSup_le
  intro D
  apply le_trans _ (direct_bound hz a (h D))
  unfold law
  rw [← (grid_slices 1 n D).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  exact measure_mono (fun _ hω => hω.2)

theorem offer_wait (ht : t ≤ n) (ht' : (n:ℝ) ≤ t+1) (S U : Set ℤ) (a : ℝ) :
    clocks t (offers t S U a) ≤ clocks n (offers n S U (a+10)) := by
  let r := (n:ℝ≥0)-t
  have he : t+r = n := add_tsub_cancel_of_le ht
  have hj : MeasurePreserving join ((clocks t).prod (clocks r)) (clocks n) := by
    rw [← he]
    exact join_clocks _ _
  rw [← hj.measure_preimage (offers_measurable _ _ _ _).nullMeasurableSet,
    ← (measurePreserving_fst (ν := clocks r)).measure_preimage
      (offers_measurable _ _ _ _).nullMeasurableSet]
  apply measure_mono
  rintro ⟨ω,η⟩ ⟨x,hx,y,hy,D,k,hl,hk⟩
  exact ⟨x,hx,y,hy,D,k,by simpa [join] using hl.append (Leg.wait (η D) y),
    by rw [NNReal.coe_natCast];linarith only [hk,speed_ten,
      mul_le_mul_of_nonneg_left ht' speed_pos.le]⟩

theorem duration_offers (hz : 0 ≤ z) (ht : t ≤ n) (ht' : (n:ℝ) ≤ t+1)
    (h : ∀ D, meanFixed D n z S U ≤ factor b) (a : ℝ) :
    clocks t (offers t S U a) ≤ factor (b+z*(a+10)) :=
  (offer_wait ht ht' S U a).trans (offer_bound hz _ h)

end
end KPZ.Centered
