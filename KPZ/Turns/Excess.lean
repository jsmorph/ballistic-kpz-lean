module

public import KPZ.Turns.Mean

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

theorem weighted_displacement (α : ℝ) (n j : ℕ) (y : ℤ) :
    (1-missed n y)*y ≤ ((n:ℝ)+B n y/price α j)*angle α j := by
  have hp := price_pos α j
  have hv := angle_pos α j
  have h : tiltSpeed (price α j/angle α j) ≤ speed+price α j := by
    simpa only [angle,one_mul,div_one] using tilt_width hp zero_lt_one
  have ht := mean_tilt n y (price α j/angle α j)
  rw [NNReal.coe_natCast] at ht
  apply le_of_mul_le_mul_left _ (div_pos hp hv)
  rw [show price α j/angle α j*(((n:ℝ)+B n y/price α j)*angle α j) =
    price α j*n+B n y by field_simp]
  linarith only [ht,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

namespace Flat

variable (F : Flat α)

theorem mean_displacement (T : ℕ) (hδ : 0 < δ) (hM : 0 < M) (hη : 0 < η) :
    ∀ᶠ i : ℕ in F.l, ∀ n : ℕ, δ*2^i ≤ (n:ℝ) → n ≤ T*duration i →
      ∀ y : ℤ, B n y ≤ M*amplitude α i →
        (y:ℝ) < n*angle α i+η*Dyad.radius α i := by
  let ε := min (1/2) (η/(8*((T:ℝ)+M)))
  have hε : 0 < ε := by unfold ε; positivity
  have h₀ : ε ≤ 1/2 := min_le_left _ _
  have h₁ : ε*(8*((T:ℝ)+M)) ≤ η :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [F.eventually (missed_small F.toSetup T hδ hM hε),F.before ε hε] with
    i hm hi n hn hn' y hy
  by_contra! he
  obtain ⟨j,hj,hv⟩ := hi
  have hp := price_pos α j
  have hW := Dyad.radius_pos α i
  have ha := angle_pos α i
  have hₐ : amplitude α i ≤ ε*price α j*2^i := (div_le_iff₀ (by positivity)).mp hj
  have hb : B n y / price α j ≤ M*ε*2^i := by
    rw [div_le_iff₀ hp]
    linarith only [hy,mul_le_mul_of_nonneg_left hₐ hM.le]
  have hc : (1-ε)*(n*angle α i+η*Dyad.radius α i) ≤
      ((n:ℝ)+M*ε*2^i)*((1+ε)*angle α i) := by
    apply le_trans _ ((weighted_displacement α n j y).trans _)
    · exact mul_le_mul (sub_le_sub_left (hm n hn hn' y hy) _) he (by positivity)
        (by linarith only [h₀,hm n hn hn' y hy])
    exact mul_le_mul (by gcongr) hv (angle_pos _ _).le (by positivity)
  have ht : (n:ℝ) ≤ T*2^i := by simpa using Nat.cast_le (α := ℝ) |>.mpr hn'
  unfold Dyad.radius at hc hW
  linarith only [hc,mul_le_mul_of_nonneg_right h₁ hW.le,
    mul_le_mul_of_nonneg_right h₀ (mul_pos hη hW).le,
    mul_le_mul_of_nonneg_right h₀ (mul_pos (mul_pos hM hε) hW).le,
    mul_le_mul_of_nonneg_right ht (mul_pos hε ha).le,mul_pos hη hW,
    mul_pos (mul_pos hM hε) hW]

theorem offer_small (hT : 0 < T) (hδ : 0 < δ) (hM : 0 < M) (hη : 0 < η) (hq : 0 < q) :
    ∀ᶠ i : ℕ in F.l, ∀ n : ℕ, δ*2^i ≤ (n:ℝ) → n ≤ T*duration i →
      ∀ x y : ℤ, n*angle α i+η*Dyad.radius α i ≤ |(y:ℝ)-x| →
        (clocks n).real (offer n x y (M*amplitude α i)) ≤ q := by
  obtain ⟨K,hK,h⟩ := mean_of_offer F.toSetup hT hδ hq hM
  filter_upwards [F.eventually h,F.mean_displacement T hδ hK hη] with i h h' n hn hn' x y hxy
  rw [offer_prob]
  by_contra! he
  rw [← Int.cast_sub,← Int.cast_abs] at hxy
  exact (h' n hn hn' _ (h n hn hn' _ he.le)).not_ge hxy


theorem crossing_small (T : ℕ) (hM : 0 < M) (hη : 0 < η) (hq : 0 < q) :
    ∀ᶠ i : ℕ in F.l, ∀ n : ℕ, n ≤ T*duration i → ∀ (D : Box) (x y : ℤ),
      n*angle α i+η*Dyad.radius α i ≤ |(y:ℝ)-x| →
        (law D n).real (crossing {x} {y} (M*amplitude α i)) ≤ q := by
  let ν := min (1/2) (η/8)
  have hν : 0 < ν := by unfold ν; positivity
  have h₀ : ν ≤ 1/2 := min_le_left _ _
  have h₁ : ν ≤ η/8 := min_le_right _ _
  obtain ⟨K,hK,h⟩ := vertical F.toSetup (T+2) hν
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop hν
  have ho := F.offer_small (by omega : 0 < T+2) hν (by positivity : 0 < M+2*K)
    (half_pos hη) (show 0 < q/4 by positivity)
  filter_upwards [F.eventually h,F.eventually (ht.eventually_ge_atTop 1),ho] with
    i h hi ho n hn D x y hxy
  let k := ⌈ν*2^i⌉₊
  have hk : ν*2^i ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) ≤ 2*ν*2^i := by
    have hh : (k:ℝ) < ν*2^i+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hh,hi]
  have hk₀ : k ≤ duration i := by
    rw [← Nat.cast_le (α := ℝ),cast_duration]
    linarith only [hk',mul_le_mul_of_nonneg_right h₀ (by positivity : (0:ℝ) ≤ 2^i)]
  let N := k+n+k
  have hN : N ≤ (T+2)*duration i := by rw [add_mul]; unfold N; omega
  have hxy' : N*angle α i+η/2*Dyad.radius α i ≤ |(y:ℝ)-x| := by
    unfold N
    push_cast
    unfold Dyad.radius at hxy ⊢
    linarith only [hxy,mul_le_mul_of_nonneg_right hk' (angle_pos α i).le,
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (2:ℝ)^i*angle α i from (Dyad.radius_pos _ _).le)]
  have ht := ho N (hk.trans (Nat.cast_le.mpr (by unfold N; omega))) hN x y hxy'
  apply le_trans _ ((le_div_iff₀' (by norm_num : (0:ℝ)<4)).mp ht)
  exact attach_window (s := K*amplitude α i) (h := k) (by unfold N; omega) D
    (fun j hj hj' => h _ (hk.trans (Nat.cast_le.mpr hj)) (by unfold N at *; omega) _)
    (fun j hj hj' => h _ (hk.trans (Nat.cast_le.mpr (by unfold N at *; omega)))
      (by unfold N at *; omega) _) (by linarith)

theorem weight_small {θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) (hη : 0 < η) (b : ℝ) :
    ∀ᶠ i : ℕ in F.l, ∀ n : ℕ, n ≤ T*duration i → ∀ (D : Box) (x y : ℤ),
      n*angle α i+η*Dyad.radius α i ≤ |(y:ℝ)-x| →
        meanFree D n (θ/amplitude α i) {x} {y} ≤ factor b := by
  obtain ⟨M,_,hm⟩ := F.free_bound hT (show 0 < 2*θ by positivity)
  have hp := testMass_pos b M
  let R := (|b|+2)/θ
  have hR : 0 < R := by unfold R; positivity
  filter_upwards [F.eventually hm,F.crossing_small T hR hη (half_pos hp)] with
    i hm hi n hn D x y hxy
  by_contra! he
  have ha := amplitude_pos α i
  have hc : -(θ/amplitude α i*(R*amplitude α i)) ≤ b-2 := by
    rw [mul_left_comm,div_mul_cancel₀ _ ha.ne',show R*θ=|b|+2 from div_mul_cancel₀ _ hθ.ne']
    linarith only [neg_le_abs b]
  have ht := hm n hn D {x} {y} (Or.inl (short_singleton (Dyad.radius_pos _ _).le _))
  rw [mul_div_assoc] at ht
  have h := (large_free (by positivity) hc he ht).trans (hi n hn D x y hxy)
  linarith only [h,hp]

end Flat

end
end KPZ.Turns
