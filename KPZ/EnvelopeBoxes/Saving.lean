module

public import KPZ.EnvelopeBoxes.Basic

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

variable {n : ℕ} {S U : Set ℤ} {K L : ℝ}

theorem padding (hD : 0 ≤ D) :
    ∃ K C : ℝ, 1 ≤ K ∧ 1 ≤ C ∧ ∀ {t : ℝ≥0} {a m : ℝ} {T : ℝ≥0}, Admissible t a →
      K*t ≤ T → (T:ℝ) ≤ m*t → ∀ x y : ℤ, |(y:ℝ)-x| ≤ D*widthAt t a →
      1/2 ≤ (clocks T).real (offer T x y (C*m*a)) := by
  obtain ⟨C,hC,h⟩ := half_offer
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let K := (N:ℝ)+1+2*D
  have hK : 1 ≤ K := by unfold K; linarith [N.coe_nonneg]
  refine ⟨K,2+2*C,hK,by linarith,?_⟩
  intro t a m T ha hl hu x y hx
  have ht : 1 ≤ (t:ℝ) := by exact_mod_cast ha.base
  have hk := (le_mul_of_one_le_right (zero_le_one.trans hK) ht).trans hl
  have ht' : t ≤ T := NNReal.coe_le_coe.mp ((le_mul_of_one_le_left t.coe_nonneg hK).trans hl)
  have hD' : 2*(D*t) ≤ T := by
    have h' : 2*D ≤ K := by unfold K; linarith [N.coe_nonneg]
    linarith only [mul_le_mul_of_nonneg_right h' t.coe_nonneg,hl]
  apply hN T (NNReal.coe_le_coe.mp (by unfold K at hk; linarith))
    x y (by linarith only [hx,hD',mul_le_mul_of_nonneg_left ha.width_le hD])
  have hs := ha.shape ht' hu (show D*t ≤ T from by linarith [T.coe_nonneg]) hx
  linarith only [hs,mul_le_mul_of_nonneg_left (ha.beta ht' hu) (zero_le_one.trans hC)]

private theorem attached (ha : Admissible t a)
    (hx : Short S (D * widthAt t a)) (hy : Short U (D * widthAt t a))
    {h H : ℕ} (hh : 0 < h) (he : h+n+h = H) (hm : (H:ℝ) ≤ m*t)
    (hc : ∀ i : ℕ, h ≤ i → i ≤ H → ∀ x y : ℤ, |(y:ℝ)-x| ≤ D * widthAt t a →
      1/2 ≤ (clocks i).real (offer i x y L)) :
    (grid 1 n).real (link (block 0 n S) (block 0 n U) (-u*a+2*speed)) ≤
      4*exp (m - (u*a-2*speed-2*L)/beta t) := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  refine (shift_link (h := h) (H := H) (by omega) _ _ _).trans ?_
  apply le_trans (attach_points (A := block h n S) (B := block h n U) (H := H) (x := x) (y := y)
    (s := L) (w := -(u*a-2*speed-2*L))
    (fun a ha => ha.1.2.trans (by omega)) (fun b hb => hb.1.2.trans (by omega)) ?_ ?_
    (by linarith))
  · rw [← offers_singleton]
    exact mul_le_mul_of_nonneg_left
      (offers_start (zero_lt_one.trans_le ha.base) (by
        exact_mod_cast (by omega : 0 < H)) (by simpa using hm) x {y}) (by norm_num)
  · intro p hp
    apply hc _ hp.1.1 (hp.1.2.trans (by omega))
    rw [abs_of_nonneg (sub_nonneg.mpr (hx _ hp.2).1)]
    linarith only [(hx _ hp.2).2]
  · intro p hp
    have hp' := hp.1.2
    apply hc _ (by omega) (Nat.sub_le _ _)
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hy _ hp.2).1)]
    linarith only [(hy _ hp.2).2]

theorem integer_saving (hD : 0 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℝ≥0} {a m : ℝ} {n : ℕ}, Admissible t a →
      (n:ℝ) ≤ m*t → ∀ S U : Set ℤ, Short S (D*widthAt t a) → Short U (D*widthAt t a) →
      ∀ u : ℝ, (grid 1 n).real (link (block 0 n S) (block 0 n U) (-u*a + 2*speed)) ≤
        4*exp (C*(m+1)-u/4) := by
  obtain ⟨K,C,hK,hC,h⟩ := padding hD
  have hK' := zero_lt_one.trans_le hK
  have hC' := zero_lt_one.trans_le hC
  let P := (C+1)*(2*K+2)+speed
  have hP : 1 ≤ P := by
    unfold P
    nlinarith [speed_pos]
  refine ⟨P,hP,?_⟩
  intro t a m n ha hn S U hx hy u
  have ht : 1 ≤ (t:ℝ) := by exact_mod_cast ha.base
  have hm := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hn) ha.time
  let j := ⌈K*t⌉₊
  have hj : K*t ≤ (j:ℝ) := Nat.le_ceil _
  have hj' : (j:ℝ) ≤ K*t+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hj₀ : 0 < j := Nat.cast_pos.mp ((mul_pos hK' ha.time).trans_le hj)
  let M := m+2*K+2
  have hM : 0 < M := by unfold M; positivity
  have hj₂ : ((j+n+j:ℕ):ℝ) ≤ M*t := by
    push_cast
    unfold M
    linarith only [ht,hj',hn]
  have hh : (grid 1 n).real (link (block 0 n S) (block 0 n U) (-u*a + 2*speed)) ≤
      4*exp (M - (u*a-2*speed-2*(C*M*a))/beta t) := by
    apply attached ha hx hy hj₀ rfl hj₂
    intro i hi hi'
    apply h ha
    · simpa using hj.trans (Nat.cast_le.mpr hi)
    simpa using (Nat.cast_le.mpr hi').trans hj₂
  have hlo : (C+1)*M+speed ≤ P*(m+1) := by
    unfold M P
    nlinarith only [mul_nonneg hm (mul_nonneg (show 0 ≤ C+1 by linarith)
      (show 0 ≤ 2*K+1 by linarith)),mul_nonneg hm speed_pos.le]
  rcases le_or_gt (u/4) (P*(m+1)) with hu|hu
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_exp (sub_nonneg.mpr hu)))
  refine hh.trans (mul_le_mul_of_nonneg_left (exp_monotone ?_) (by norm_num))
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (beta_pos _)]
  have he : 0 ≤ M - (P*(m+1)-u/4) := by linarith
  apply (mul_le_mul_of_nonneg_left ha.lower he).trans
  linarith only [mul_le_mul_of_nonneg_right hlo ha.pos.le,
    mul_le_mul_of_nonneg_left ha.one speed_pos.le,mul_pos (by linarith [mul_pos (zero_lt_one.trans_le hP) (show 0 < m+1 by linarith)] : 0 < u) ha.pos]

/-- The time window may have an arbitrary additional gap m.  Neither
constant depends on the relative positions of the two sets. -/
theorem saving (hD : 0 ≤ D) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℝ≥0} {a s m : ℝ}, Admissible t a → 0 ≤ s → 0 ≤ m →
      ∀ S U : Set ℤ, Short S (D*widthAt t a) → Short U (D*widthAt t a) →
      ∀ u : ℝ, process.real (finds s ((m+T)*t) S U (-u*a)) ≤ C*exp (C*m-u/4) := by
  obtain ⟨K,hK,h⟩ := integer_saving hD
  let C := K + 4*exp (K*(T+2))
  have hc : K ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,hK.trans hc,?_⟩
  intro t a s m ha hs hm S U hx hy u
  have ht : 1 ≤ (t:ℝ) := by exact_mod_cast ha.base
  have hn : (⌈(m+T)*t⌉₊:ℝ) ≤ (m+T+1)*t := by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    linarith only [ht]
  refine (found_link hs (Nat.le_ceil _) le_rfl S U).trans ((h ha hn S U hx hy u).trans ?_)
  have he : K*(m+T+1+1)-u/4 ≤ K*(T+2)+(C*m-u/4) := by
    linarith only [mul_le_mul_of_nonneg_right hc hm]
  apply (mul_le_mul_of_nonneg_left (exp_monotone he) (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans hK)) (exp_pos _).le

end
end KPZ.EnvelopeBoxes
