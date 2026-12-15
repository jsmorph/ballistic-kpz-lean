module

public import KPZ.RoadUpper.Wall

@[expose] public section

namespace KPZ.RoadUpper

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad Barrier
open scoped Witness

variable {α r s t p q : ℝ} {i j n h H R : ℕ} {x y z : ℤ} {ω : Sample n} {D : Box}

theorem shift_flight (hh : h+n ≤ H) (x y : ℤ) (r : ℝ) :
    (grid 1 n).real (flight n {x} {y} r) ≤
      (grid 1 H).real (link (block h n {x}) (block h n {y}) r) := by
  have hm : MeasurableSet (flight n {x} {y} r) :=
    link_measurable (fun b hb => by simpa using hb.1.2) _ _
  rw [← (part_grid 1 hh).measureReal_preimage hm.nullMeasurableSet]
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨⟨i,u⟩,hu,⟨j,v⟩,hv,hij,D,k,hl,hk⟩
  have hi : i ≤ n := by simpa using hu.1.2
  have hj : j ≤ n := by simpa using hv.1.2
  change i ≤ j at hij
  refine ⟨(h+i,u),⟨⟨by simp,by simp [hi]⟩,hu.2⟩,(h+j,v),
    ⟨⟨by simp,by simp [hj]⟩,hv.2⟩,by simpa,D,k,?_,?_⟩
  · have he := part_slab hh (l := i) (k := j-i) (by omega) ω D
    rw [Nat.add_assoc,Nat.add_sub_of_le hij] at he
    change Leg (slab (h+i) (h+j) ω D) u v k
    rw [he,← slices_part (by omega)]
    exact hl
  simp only [Nat.add_sub_add_left]
  exact hk

theorem long_flight (A : Setup α) (hq : 0 < q) (hr : 0 < r) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, n ≤ duration i →
      ∀ y : ℤ, L*Dyad.radius α i ≤ |(y:ℝ)| →
      (grid 1 n).real (flight n {0} {y} (r*amplitude α i)) ≤ q := by
  let K := 8*A.D+r
  have hD := A.D_pos
  have hK : 0 < K := by unfold K; positivity
  let L := 4*(2+2*A.D+K)/q
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  filter_upwards [A.vertical,eventually_ge_atTop 1] with i hv hi n hn y hy
  let h := duration (i-1)
  have he : duration i = 2*h := by
    unfold h duration
    rw [← pow_succ',Nat.sub_add_cancel hi]
  have hh : (2:ℝ)^i/2 ≤ (h:ℝ) := by
    rw [← cast_duration,div_le_iff₀' (by norm_num)]
    exact_mod_cast he.le
  let H := 2*duration i
  have hh' : h+n ≤ H := by unfold H; omega
  have hs : (grid 1 n).real (flight n {0} {y} (r*amplitude α i)) ≤
      4*(clocks H).real (offer H 0 y (K*amplitude α i)) := by
    apply (shift_flight hh' _ _ _).trans
    apply attach_points (A := block h n {0}) (B := block h n {y}) (s := 4*A.D*amplitude α i)
      (fun _ ha => ha.1.2.trans hh') (fun _ ha => ha.1.2.trans hh') _ _
      (by unfold K; linarith)
    · intro a ha
      rw [show a.2 = 0 from ha.2]
      exact hv _ (hh.trans (Nat.cast_le.mpr ha.1.1)) (ha.1.2.trans hh') _
    intro b hb
    have hb' := hb.1.2
    rw [show b.2 = y from hb.2]
    exact hv _ (hh.trans (Nat.cast_le.mpr (by omega))) (Nat.sub_le _ _) _
  have hw := Dyad.radius_pos α i
  have ht := A.far_offer i 0 y hK
  rw [Int.cast_zero,sub_zero] at ht
  apply hs.trans
  apply le_of_mul_le_mul_right _ (mul_pos hL hw)
  apply (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤
    4*(clocks H).real (offer H 0 y (K*amplitude α i)))).trans
  rw [mul_assoc,← mul_assoc q,show q*L=4*(2+2*A.D+K) from mul_div_cancel₀ _ hq.ne',mul_assoc 4]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

end
end KPZ.RoadUpper
