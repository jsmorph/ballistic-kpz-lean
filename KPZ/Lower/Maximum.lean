module

public import KPZ.Lower.Excess

@[expose] public section

namespace KPZ.Lower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Realize

variable {F : Filter ℕ} {U : Ultrafilter ℕ} {C : ℕ → Setup} {c : Setup} {J P T R D : ℕ}
  {h K ξ δ p q : ℝ}

def second (P : ℕ) := (6*joinBound P)^2 * lightMoment P

theorem second_nonneg (P : ℕ) : 0 ≤ second P :=
  mul_nonneg (sq_nonneg _) (lightMoment_pos P).le

theorem backup (c : Setup) (hs : Spacing J P) (ht : 3*P+2 ≤ T)
    (hr : 2 ≤ R) (h : ℝ) :
    ∃ Z : Inputs → ℝ, Integrable (fun ω => Z ω^2) (inputs c.Λ) ∧
      (∫ ω, Z ω^2 ∂inputs c.Λ) ≤ second P*T^2 ∧ ∀ ω, -Z ω ≤ X c P T R h ω := by
  obtain ⟨w,hw⟩ := backup_plan hs ht
  refine ⟨c.chargeList P w,charge_int c P _ hw,?_,?_⟩
  · apply (charge_moment c P hw (by decide) (by decide)).trans
    simp only [finish,Prod.fst_zero,sub_zero,Int.toNat_natCast]
    conv_rhs => rw [second,mul_right_comm,← mul_pow]
    apply mul_le_mul_of_nonneg_right _ (lightMoment_pos P).le
    have hj := joinBound_pos P
    have ht' : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
    apply pow_le_pow_left₀ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left ht' hj.le]
  intro ω
  obtain ⟨q,hf,hq⟩ := Feasible.of_plan (c := c) hs hr ht hw ω
  have hu := hf.le_X h
  rw [Int.cast_zero,mul_zero,zero_sub] at hu
  exact (neg_le_neg ((le_abs_self _).trans hq)).trans hu

theorem high_lower [F.NeBot] (hs : Spacing J P) (R : ℕ) (h : ℝ)
    (hd : 0 < δ) (hq : 0 < q) :
    ∃ D ≥ R+2, ∀ᶠ T : ℕ in atTop, ∀ᶠ n in F,
      (inputs (C n).Λ).real (below (support F C P h) δ T (X (C n) P T D h)) ≤ q := by
  have he : 0 < δ/3 := by positivity
  obtain ⟨u,a,ha,hi,hk⟩ := near_support F C hs h he
  obtain ⟨B,hB⟩ := exists_nat_gt (2+2*|u|+δ/3)
  refine ⟨max B R+2,by omega,?_⟩
  filter_upwards [realize_floor hs ha hi he hq,eventual_small |h| he,
    eventually_ge_atTop 15503] with T he' hT ht
  filter_upwards [he'] with n hn
  apply (measureReal_mono _ (measure_ne_top _ _)).trans hn
  intro ω hω hr
  have h₁ := hr.lower ht (hB.le.trans (Nat.cast_le.mpr (le_max_left B R))) he h
  exact (show X (C n) P T (max B R+2) h ω < _ from hω).not_ge
    ((show (support F C P h-δ)*T ≤ (h*u-a-δ/3)*T-|h| by
      linarith only [hT,mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg T)]).trans h₁)

theorem maximum_tail (hs : Spacing J P) (hK : Supports (U:Filter ℕ) C P h K)
    (R : ℕ) (hx : 0 < ξ) (hp : 0 < p) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ),
      (inputs (C n).Λ).real (above K ξ T (X (C n) P T (R+2) h)) ≤ p := by
  let H := support (U:Filter ℕ) C P h
  have hH : H ≤ K := support_le hs hK
  obtain ⟨L,hl,q,hq,hL,hq'⟩ := tail_choice H hp hx (second_nonneg P)
  have hd : 0 < p*ξ/4 := by positivity
  obtain ⟨D,hD,hd'⟩ := high_lower (F := (U:Filter ℕ)) (C := C) hs R h hd hq
  have hD' : 2 ≤ D := by omega
  filter_upwards [hd',(supports_optimal hK).upper hs D hD' _ hd,
    eventually_ge_atTop (3*P+2)] with T ht hm hT
  filter_upwards [ht,hm] with n hn hmean
  obtain ⟨Z,hz,hz',hb⟩ := backup (C n) hs hT hD' h
  have ha := allowed (C n) hs hD' hT
  have hu := upper_tail (Y := X (C n) P T D h) (ha.measurable h) (ha.integrable h)
    hz hb (by exact_mod_cast (show 0 < T by omega)) hp hx hl hL hq' hmean hz' hn
  apply (measureReal_mono _ (measure_ne_top _ _)).trans hu
  intro ω hω
  obtain ⟨j,_,hf⟩ := (allowed (C n) hs (show 2 ≤ R+2 by omega) hT).value_mem h ω
  have hl' := (hf.mono hD).le_X h
  rw [sub_sub_cancel] at hl'
  exact (mul_le_mul_of_nonneg_right (add_le_add_left hH ξ) (Nat.cast_nonneg T)).trans
    ((show (K+ξ)*T ≤ _ from hω).trans hl')

theorem maximum_local (hs : Spacing J P) (hK : Supports (U:Filter ℕ) C P h K)
    (R : ℕ) (hx : 0 < ξ) (hp : 0 < p) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ),
      (inputs (C n).Λ).real {ω | ∃ j q, Feasible (C n) P T R ω j q ∧
        q < h*j-(K+ξ)*T} ≤ p := by
  filter_upwards [maximum_tail hs hK R hx hp] with T ht
  filter_upwards [ht] with n hn
  apply (measureReal_mono _ (measure_ne_top _ _)).trans hn
  rintro ω ⟨j,q,hf,hq⟩
  exact (show (K+ξ)*T ≤ h*j-q by linarith only [hq]).trans
    ((hf.mono (Nat.le_add_right R 2)).le_X h)

end
end KPZ.Lower
