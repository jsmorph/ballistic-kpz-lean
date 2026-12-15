module

public import KPZ.BoxBounds.Scale

@[expose] public section

namespace KPZ.BoxBounds

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields PressureBlocks Barrier
noncomputable section

variable {n : ℕ} {t : ℝ≥0} {r a b A R u : ℝ} {x y : ℤ}

variable {ε : ℝ}

theorem relative (he : 0 < ε) (he' : ε ≤ 1/2) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℤ,
      (n:ℝ)^M * (clocks n).real
        {ω | ¬ NearTest ε n 0 x (ε*(n:ℝ)^(45/100:ℝ)) ω} ≤ 1 := by
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ := Centered.tail.relative_point angular_contraction
    Centered.window_tail (near_mean angular_contraction Centered.tail beta_growth) he he'
  obtain ⟨γ,hγ,hγ',hm⟩ := power_margin hp hδ (C/ε)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually (h.and hm),
    polynomial_decay hγ zero_lt_one C M 0,eventually_ge_atTop 1] with n hh hs hn x
  obtain ⟨h,hm⟩ := hh
  rw [NNReal.coe_natCast] at hm
  rw [pow_zero,div_one,neg_one_mul] at hs
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu := h ((n:ℝ)^γ) (one_le_rpow hn' hγ.le)
    (by rw [NNReal.coe_natCast];exact rpow_le_rpow_of_exponent_le hn' hγ') x
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀' he] at hm
  rw [mul_comm C, mul_assoc] at hs
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono ?_
    (measure_ne_top _ _)).trans hu) (by positivity : 0 ≤ (n:ℝ)^M)).trans hs
  intro ω hω hv
  exact hω fun hd hc => (hv hd hc).trans (add_le_add le_rfl hm)

theorem scale_room (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ a, Scale A n a → a < (n:ℝ)^(3/4:ℝ) ∧ 4*a ≤ speed*n := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp h).eventually
    (eventually_gt_atTop A),(tendsto_sqrt_atTop.comp h).eventually_ge_atTop (4*A/speed),
    eventually_gt_atTop 0] with n hn hs hn' a ha
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hq := Real.sqrt_pos_of_pos hp
  constructor
  · apply ha.upper.trans_lt
    rw [show (3/4:ℝ)=1/4+1/2 by norm_num,rpow_add hp,← sqrt_eq_rpow]
    exact mul_lt_mul_of_pos_right hn hq
  change 4*A/speed ≤ √(n:ℝ) at hs
  have hv := mul_le_mul_of_nonneg_right ((div_le_iff₀' speed_pos).mp hs) hq.le
  rw [mul_assoc speed,Real.mul_self_sqrt hp.le] at hv
  linarith only [hv,ha.upper]

theorem cheap (A : ℝ) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : ℤ) (a : ℝ), Scale A n a → |(x:ℝ)| ≤ n/2 →
      shapeCost n 0 x ≤ a → (n:ℝ)^M * (clocks n).real (offer n 0 x (4*a))ᶜ ≤ 1 := by
  filter_upwards [relative (by norm_num : (0:ℝ) < 1/2) le_rfl M,scale_room A] with n h he
    x a ha hx hc
  obtain ⟨hu,hv⟩ := he a ha
  have hp := zero_lt_one.trans_le ha.base
  have h₁ : |((x:ℝ)-(0:ℤ))/(n:ℝ≥0)| ≤ 1/2 := by
    rw [NNReal.coe_natCast,Int.cast_zero,sub_zero,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left (real_mono_ae ?_) (by positivity : 0 ≤ (n:ℝ)^M))
    (h x)
  filter_upwards [finite_depth n] with ω hd hω hq
  apply hω
  rw [← NNReal.coe_natCast] at hv hu
  apply offer_of_Q0 (hd _) hv
  have hd' := (abs_le.mp (hq h₁ (hc.trans_lt hu))).2
  linarith only [hd',hc,ha.lower,ha.pos]

theorem saves (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (S U : Set ℤ), ((∃ x, S = {x}) ∨ (∃ y, U = {y})) →
      ∀ u : ℝ, 1 ≤ u → (n:ℝ)^M * (grid 1 n).real
        (link (block 0 n S) (block 0 n U) (-(u*(n:ℝ)^(45/100:ℝ)))) ≤ exp (-u) := by
  obtain ⟨A⟩ := Centered.regime_exists
  obtain ⟨L,hL,h⟩ := A.A.cross_tail (by decide : 0 < 2) zero_lt_one
  obtain ⟨I,hI⟩ := eventually_atTop.mp (h.and A.envelope)
  obtain ⟨γ,hγ,_,hm⟩ := power_margin zero_lt_one zero_lt_one (2*A.K)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually
    (hm.and (Centered.dyadic_time I)),polynomial_decay hγ zero_lt_one L M 0,
    eventually_ge_atTop 1] with n hn he hn' S U hs u hu
  obtain ⟨hm,i,hi,h₁,h₂⟩ := hn
  rw [NNReal.coe_natCast] at h₁ h₂ hm
  have hn'' : n ≤ 2 * Dyad.duration i := by
    rw [← Nat.cast_le (α := ℝ)]
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Dyad.cast_duration] using h₂
  obtain ⟨ht,hb⟩ := hI i hi
  have hK := zero_lt_one.trans_le A.hK
  have hb' := beta_mono (by positivity : 0 < (2:ℝ≥0)^i)
    (show (2:ℝ≥0)^i ≤ n by exact_mod_cast h₁)
  have hv : 1 ≤ (n:ℝ)^γ := one_le_rpow (by exact_mod_cast hn') hγ.le
  have hs' : Short S (Dyad.radius A.α i) ∨ Short U (Dyad.radius A.α i) := by
    rcases hs with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact Or.inl (short_singleton (Dyad.radius_pos _ _).le _)
    exact Or.inr (short_singleton (Dyad.radius_pos _ _).le _)
  have ha := hb.trans (mul_le_mul_of_nonneg_left hb' hK.le)
  rw [rpow_one] at hm
  have hle : (u+(n:ℝ)^γ)*Contact.amplitude A.α i ≤ u*(n:ℝ)^(45/100:ℝ) := by
    have h₃ : u+(n:ℝ)^γ ≤ u*(2*(n:ℝ)^γ) := by nlinarith
    refine (mul_le_mul h₃ ha (Contact.amplitude_pos _ _).le (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ u)]
  have hh := ht n hn'' S U hs' (u+(n:ℝ)^γ)
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono
    (link_mono Set.Subset.rfl Set.Subset.rfl (neg_le_neg hle))
    (measure_ne_top _ _)).trans hh) (by positivity : 0 ≤ (n:ℝ)^M)).trans ?_
  rw [pow_zero,div_one,neg_one_mul] at he
  rw [neg_one_mul,neg_add,add_comm,exp_add]
  calc
    _ = (L*(n:ℝ)^M*exp (-((n:ℝ)^γ))) * exp (-u) := by ring
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le he

theorem pass (A : ℝ) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : ℤ) (a : ℝ), Scale A n a → |(x:ℝ)| ≤ n/2 →
      shapeCost n 0 x ≤ a →
      (n:ℝ)^M * (grid 1 n).real {ω | ¬Passage ω {0} {x} (6*a)} ≤ 3 := by
  filter_upwards [cheap A M,saves M] with n hc hs x a ha hx h
  have he := hs {0} Set.univ (Or.inl ⟨_,rfl⟩) 1 le_rfl
  have hf := hs Set.univ {x} (Or.inr ⟨_,rfl⟩) 1 le_rfl
  rw [one_mul] at he hf
  have hp := passage_chance n {0} {x} (4*a) ((n:ℝ)^(45/100:ℝ))
  rw [offers_singleton] at hp
  have hh := hc _ _ ha hx h
  rw [probReal_compl_eq_one_sub (offer_measurable _ _ _ _)] at hh
  change (n:ℝ)^M * (grid 1 n).real {ω | Passage ω {0} {x} (6*a)}ᶜ ≤ _
  rw [probReal_compl_eq_one_sub (passage_measurable _ _ _)]
  have hle : 4*a+2*(n:ℝ)^(45/100:ℝ) ≤ 6*a := by linarith only [ha.lower]
  have hl := measureReal_mono (μ := grid 1 n)
    (show {ω | Passage ω {0} {x} (4*a+2*(n:ℝ)^(45/100:ℝ))} ⊆
      {ω | Passage ω {0} {x} (6*a)} from fun _ h => h.mono hle) (measure_ne_top _ _)
  have hu : exp (-1) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  linarith only [hh,he,hf,hu,mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (n:ℝ)^M),
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n:ℝ)^M)]

theorem fixed (A : ℝ) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : ℤ) (a : ℝ), Scale A n a → |(x:ℝ)| ≤ n/2 →
      shapeCost n 0 x ≤ a → ∀ u : ℝ, 1 ≤ u →
        (n:ℝ)^M * (grid 1 n).real {ω | C*u*a < cost {0} {x} ω} ≤ C*exp (-u) := by
  obtain ⟨B,c,hB,hc,h⟩ := Barrier.endpoint_exponential
  let k := 1+2/c
  have hk : 1 ≤ k := le_add_of_nonneg_right (by positivity)
  let C := 6 + 6*B*k + √(3*B)
  have hk' := zero_lt_one.trans_le hk
  have hC : 6 ≤ C := le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
    (sqrt_nonneg _)
  refine ⟨C,by linarith,?_⟩
  filter_upwards [pass A (2*M),pass A 1,h,eventually_ge_atTop 4] with n hf hg h hn
    x a ha hx hs u hu
  have ha' := ha.pos
  have hg' := hg x a ha hx hs
  rw [pow_one] at hg'
  have hprob : (grid 1 n).real {ω | ¬Passage ω {0} {x} (6*a)} ≤ 3/4 := by
    have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith only [hg',mul_le_mul_of_nonneg_right hn'
      (measureReal_nonneg (μ := grid 1 n) (s := {ω | ¬Passage ω {0} {x} (6*a)}))]
  have hpow := ha.lower.trans (by linarith : a ≤ 6*a)
  have hh := h (6*a) hpow x (by linarith [abs_nonneg (x:ℝ)]) hprob (k*u)
    (one_le_mul_of_one_le_of_one_le hk hu)
  let P := (grid 1 n).real {ω | C*u*a < cost {0} {x} ω}
  have hP : 0 ≤ P := measureReal_nonneg
  have h₁ : (n:ℝ)^(2*M) * P ≤ 3 := by
    have hl : 6*a ≤ C*u*a := mul_le_mul_of_nonneg_right
      (hC.trans (le_mul_of_one_le_right (by linarith) hu)) ha'.le
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _))
      (by positivity : 0 ≤ (n:ℝ)^(2*M))) (hf _ _ ha hx hs)
    exact fun ω hw hp => not_le.mpr hw (Passage.bound hp |>.trans hl)
  have h₂ : P ≤ B*exp (-u-u) := by
    have hl : B*(k*u)*(6*a) ≤ C*u*a := by
      have hB' : 6*B*k ≤ C := by unfold C; linarith [Real.sqrt_nonneg (3*B)]
      linarith only [mul_le_mul_of_nonneg_right hB' (by positivity : 0 ≤ u*a)]
    refine ((measureReal_mono (fun _ h => lt_of_le_of_lt hl h) (measure_ne_top _ _)).trans
      hh).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB.le)
    have he : c*k=c+2 := by unfold k;field_simp
    linarith only [mul_pos hc (zero_lt_one.trans_le hu),congrArg (·*u) he]
  have h₃ : √(3*B) ≤ C := by unfold C; linarith [mul_pos hB hk']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (√(3*B)),sq_sqrt (by positivity),sq (exp _),← exp_add,← sub_eq_add_neg]
  change ((n:ℝ)^M * P)^2 ≤ _
  rw [mul_pow,← pow_mul,mul_comm M]
  linarith only [mul_le_mul h₁ h₂ hP (by norm_num : (0:ℝ) ≤ 3)]

end

end KPZ.BoxBounds
