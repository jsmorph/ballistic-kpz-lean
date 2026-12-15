module

public import KPZ.EnvelopeBoxes.Refinement

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

open ClockPath Comparison.Endpoint
variable {w : ℝ → Slice} {T L : ℝ} {B : Box} {n i : ℕ}

def Travel (T : ℝ) (t : ℝ≥0) (a s : ℝ) (B : Box) (w : ℝ → Slice) :=
  ∀ i ∈ BoxBounds.tests T t a B,
    Passage (blocks w (s+i.1.1) i.1.2) {i.2.1} {i.2.2} (speed*i.1.2)

def Budget (T : ℝ) (t : ℝ≥0) (a s : ℝ) (B : Box) (w : ℝ → Slice) (L : ℝ) :=
  ∀ i ∈ BoxBounds.tests T t a B, cost {i.2.1} {i.2.2} (blocks w (s+i.1.1) i.1.2) ≤ L

theorem Travel.extend (h : Travel T t a s B w) (hb : Budget T t a s B w L)
    (hT : 2 ≤ T) (hi : (i:ℝ) ≤ T*t) (hx : x ∈ B) (hy : y ∈ B)
    (hn : Near t a n x y) :
    ∀ ε : ℝ, 0 < ε → Passage (blocks w (s+i) n) {x} {y} (L+ε) := by
  classical
  have hn' := hn.1.trans (mul_le_mul_of_nonneg_right hT t.coe_nonneg)
  have he : ((i,n),x,y) ∈ BoxBounds.tests T t a B :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hi)),
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hn'))⟩,
        Finset.mem_product.mpr ⟨hx,hy⟩⟩,hn⟩)
  exact fun _ hε => path_le (h _ he) ((hb _ he).trans_lt (lt_add_of_pos_right _ hε))

theorem stationary_leg (x : ℤ) (ω : Sample n) : Passage ω {x} {x} (speed*n) := by
  refine ⟨{x},stay x,⟨fun i _ => Finset.mem_singleton_self _,fun i => ⟨0,Leg.wait _ _,?_⟩⟩,
    rfl,rfl,?_⟩
  · simp [stay,mul_add]
  intro i j _ _ hj
  change speed*j-speed*i ≤ speed*n
  exact (sub_le_self _ (mul_nonneg speed_pos.le (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) speed_pos.le)

theorem viably_near (ha : Admissible t a) (hn : Near t a n x y) (hs : 0 ≤ s) :
    Except process (exp (-(t:ℝ)/256)) (fun ξ =>
      Passage (blocks (clocksAt ξ) s n) {x} {y} (speed*n)) := by
  rcases hn.2 with rfl|⟨hn,hx⟩
  · exact (Except.of_ae (μ := process) (Eventually.of_forall fun ξ =>
      stationary_leg x (blocks (clocksAt ξ) s n))).mono (exp_pos _).le
  have hn' : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (by linarith only [hn,ha.time])
  have hd : |(y:ℝ)-x| ≤ 3/4*n := by linarith only [hx,hn,ha.width_le,ha.time]
  exact ((viable hn' hd).pull (blocks_law hs n)).mono (exp_monotone (by linarith))

theorem spatial_count (ha : Admissible t a) (hD : 0 ≤ D)
    (hB : Short B (D * widthAt t a)) : (B.card:ℝ) ≤ (2*D+1)*t := by
  obtain ⟨z,hz⟩ := hB
  have hb : B ⊆ band z (D*widthAt t a) := by
    intro y hy
    obtain ⟨hl,hu⟩ := hz y hy
    rw [mem_band,abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [hu]
  apply (Nat.cast_le.mpr (Finset.card_le_card hb)).trans
  apply (card_band z (mul_nonneg hD ha.width_pos.le)).trans
  linarith only [mul_le_mul_of_nonneg_left ha.width_le hD,
    show 1 ≤ (t:ℝ) by exact_mod_cast ha.base]

theorem travel (hD : 0 ≤ D) (hT : 0 ≤ T) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ (a s : ℝ), Admissible t a → 0 ≤ s →
      ∀ B : Box, Short B (D*widthAt t a) →
      Except process (exp (-(t:ℝ)/512)) (fun ξ => Travel T t a s B (clocksAt ξ)) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℕ) (1/512)
    (by norm_num)).const_mul (BoxBounds.count T (2*D+1))
  rw [mul_zero] at hh
  filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually
    (hh.eventually_lt_const zero_lt_one)] with t he a s ha hs B hB
  have ht : 1 ≤ (t:ℝ) := by exact_mod_cast ha.base
  let F := fun i : BoxBounds.Test => fun ξ =>
    Passage (blocks (clocksAt ξ) (s+i.1.1) i.1.2) {i.2.1} {i.2.2} (speed*i.1.2)
  have hf : ∀ i ∈ BoxBounds.tests T t a B, Except process (exp (-(t:ℝ)/256)) (F i) :=
    fun i hi => viably_near ha (tests_near hi ht) (by positivity)
  apply (Drift.all_except hf).mono
  apply (mul_le_mul_of_nonneg_right
    (BoxBounds.tests_card hT ht (spatial_count ha hD hB) a) (exp_pos _).le).trans
  rw [show -(t:ℝ)/256=-(1/512)*t+ -(t:ℝ)/512 by ring,exp_add,← mul_assoc,
    mul_assoc (BoxBounds.count T _)]
  apply mul_le_of_le_one_left (exp_pos _).le
  rw [← rpow_natCast]
  exact he.le

theorem Travel.real (h : Travel T t a s B w) (hw : Regular w) (ht : 8 ≤ (t:ℝ)) :
    AllReach T t a s B w := by
  intro u v x y hp
  by_cases hxy : x = y
  · subst y
    exact ⟨∅,Leg.wait _ _⟩
  have hl := (hp.2.2.2.2.2.2.resolve_left hxy).1
  obtain ⟨i,n,hi,hi'⟩ := hp.inside ht (by linarith)
  apply Reach.widen hw _ hi'.start (le_add_of_nonneg_right (Nat.cast_nonneg _)) hi'.stop
  obtain ⟨A,P,hP,hx,hy,_⟩ := h ((i,n),x,y) hi
  obtain ⟨k,hk,_⟩ := hP.leg (Nat.zero_le _) le_rfl
  simp only [Set.mem_singleton_iff] at hx hy
  rw [slab_read hw, Nat.cast_zero,add_zero,hx,hy] at hk
  · obtain ⟨p,hp,he,_⟩ := hk
    exact ⟨A,p,hp,he,Nat.zero_le _⟩
  · exact Nat.zero_le _
  exact le_rfl

end
end KPZ.EnvelopeBoxes
