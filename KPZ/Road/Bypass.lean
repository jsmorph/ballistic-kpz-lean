module

public import KPZ.Road.Parallelogram

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

variable {f : Frame} {n m : ℕ} {p : Point}

theorem Rule.atPoint_avoids (r : Rule f) (a : Point) (ht : f.time ≤ f.layers)
    (h : ∀ i : ℤ, |(p.1:ℝ)-i| ≤ 10*f.layers →
      max (10*f.space) f.radius < |(p.2:ℝ)-f.line a i|) :
    (r.atPoint a).Avoids p := by
  intro ω i
  constructor
  · refine (r.atPoint_local a _ ω i ?_).1
    intro q hq _
    apply setBit_agree
    rintro rfl
    exact (not_lt_of_ge (hq.2.trans (le_max_left _ _)))
      (h i (hq.1.trans (by linarith)))
  · rintro rfl
    have h' := h i (by simp)
    exact (not_lt_of_ge ((r.atPoint_tracks a ω i).trans (le_max_right _ _))) h'

theorem Route.Avoids.high {r t : Route} (hr : r.Avoids p) (ht : t.Avoids p) :
    (r.high t).Avoids p := by
  intro ω i
  simp only [Route.high,(hr ω i).1,(ht ω i).1,true_and]
  rcases le_total (r.site ω i) (t.site ω i) with h|h
  · rw [max_eq_right h]; exact (ht ω i).2
  · rw [max_eq_left h]; exact (hr ω i).2

namespace Scale

variable (h : Scale f n m)
include h

theorem near_strip (hp : p ∈ stripBits f m) {i : ℤ} (hi : |(p.1:ℝ)-i| ≤ 10*f.layers) :
    90*(f.drift:ℝ) ≤ f.slope*i ∧ f.slope*i ≤ 111*(f.drift:ℝ) := by
  have h₁ : 100*(f.layers:ℝ) ≤ p.1 := by exact_mod_cast (strip_time hp).1
  have h₂ : (p.1:ℝ) ≤ 101*f.layers := by
    have := (strip_time hp).2
    have := h.duration
    exact_mod_cast (show p.1 ≤ 101*(f.layers:ℤ) by omega)
  have h₃ : 90*(f.layers:ℝ) ≤ i := by linarith [(abs_le.mp hi).2]
  have h₄ : (i:ℝ) ≤ 111*f.layers := by linarith [(abs_le.mp hi).1]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₃ h.speed,
    mul_le_mul_of_nonneg_left h₄ h.speed,h.winds]

theorem valley_avoids (r : Rule f) (hp : p ∈ stripBits f m) : r.valley.Avoids p := by
  apply Route.Avoids.high
  · apply Rule.atPoint_avoids r.flip _ h.time
    intro i hi
    apply lt_of_lt_of_le _ (le_abs_self _)
    simp only [Frame.line,Frame.flip,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero,add_zero]
    apply max_lt <;> linarith only [h.drift_real,h.space,h.radius,h.strip_space hp,
      (h.near_strip hp hi).1]
  · apply Rule.atPoint_avoids _ _ h.time
    intro i hi
    apply lt_of_lt_of_le _ (le_abs_self _)
    simp only [Frame.line,Int.cast_zero,sub_zero,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
    apply max_lt <;> linarith only [h.drift_real,h.space,h.radius,h.strip_space hp,
      (h.near_strip hp hi).2]

theorem ridge_eq (r : Rule f) (ω : Inputs) {i : ℤ} (hi : 100*(f.layers:ℤ) ≤ i)
    (hi' : i ≤ 100*f.layers+m) : r.ridge.site ω i = (r.atPoint 0).site ω i := by
  have hc := h.central hi hi'
  have h₁ := abs_le.mp (r.atPoint_tracks 0 ω i)
  have h₂ := (abs_le.mp (r.flip.atPoint_tracks (0,400*f.drift) ω i)).1
  have h₃ := (abs_le.mp (r.flip.atPoint_tracks 0 ω i)).2
  have h₄ := (abs_le.mp (r.atPoint_tracks (0,-400*f.drift) ω i)).2
  simp only [Frame.line,Frame.flip,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,
    sub_zero,add_zero,Int.cast_mul,Int.cast_neg,Int.cast_ofNat] at h₁ h₂ h₃ h₄
  have hpos : (r.atPoint 0).site ω i ≤ (r.flip.atPoint (0,400*f.drift)).site ω i := by
    apply (Int.cast_le (R := ℝ)).mp
    linarith! only [h₁.2,h₂,h.radius,h.drift_real,hc.2]
  have hneg : r.valley.site ω i ≤ (r.atPoint 0).site ω i := by
    apply max_le <;> apply (Int.cast_le (R := ℝ)).mp
    · linarith! only [h₁.1,h₃,h.radius,h.drift_real,hc.1]
    · linarith! only [h₁.1,h₄,h.radius,h.drift_real]
  exact (congrArg (fun x => max x (r.valley.site ω i)) (min_eq_left hpos)).trans
    (max_eq_left hneg)

theorem ridge_tracks (r : Rule f) (ω : Inputs) {i : ℤ} (hi : 100*(f.layers:ℤ) ≤ i)
    (hi' : i ≤ 100*f.layers+m) : |(r.ridge.site ω i:ℝ)-f.slope*i| ≤ f.radius := by
  rw [h.ridge_eq r ω hi hi']
  simpa only [Frame.line,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero,add_zero] using
    r.atPoint_tracks 0 ω i

theorem entrance (r : Rule f) (ω : Inputs) :
    (r.ridge.site ω (100*f.layers)-100*f.drift).natAbs ≤ n := by
  have hr := h.ridge_tracks r ω le_rfl (by omega)
  rw [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,mul_left_comm,h.winds] at hr
  have hh : (f.drift:ℝ) ≤ n := by
    exact_mod_cast (show f.drift ≤ (n:ℤ) by have := h.steps; omega)
  apply abs_cast_iff.mp
  rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  exact hr.trans (h.radius.trans hh)

theorem visits (r : Rule f) (ω : Inputs) (i : ℕ) (hi : i < m) :
    (100*(f.layers:ℤ)+i,r.ridge.site ω (100*f.layers+i)) ∈ stripBits f m := by
  let j := 100*(f.layers:ℤ)+i
  have h₁ : 100*(f.layers:ℤ) ≤ j := by unfold j; omega
  have h₂ : j ≤ 100*f.layers+m := by unfold j; omega
  have hc := h.central h₁ h₂
  have ht := abs_le.mp (h.ridge_tracks r ω h₁ h₂)
  refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h₁,?_⟩,mem_window.mpr ?_⟩
  · change j < 100*(f.layers:ℤ)+m
    unfold j
    omega
  · apply abs_cast_iff.mp
    have he : (f.drift.natAbs:ℝ) = f.drift := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,abs_of_pos h.drift_real]
    change |((r.ridge.site ω j-100*f.drift:ℤ):ℝ)| ≤ _
    rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat,he,abs_le]
    constructor <;> linarith [h.radius,h.drift_real]

theorem bypass (r : Rule f) (hn : 0 < n) :
    Bypass r.ridge r.valley (stripBits f m) (-(f.layers:ℤ)) (100*f.layers)
      (100*f.drift) (402*f.layers) n m := by
  refine ⟨h.first r,h.last r,?_,h.entrance r,h.visits r,fun _ => h.valley_avoids r,
    h.strip_card hn⟩
  have := h.duration
  omega

end Scale

end
end KPZ.Road
