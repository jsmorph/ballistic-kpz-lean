module

public import KPZ.EnvelopeBoxes.Basic

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

variable {n l : ℕ}

/-- The integer estimates allow a displacement error of eight sites. -/
structure Aimed (n : ℕ) (x y : ℤ) (a : ℝ) : Prop where
  beta_le : beta n ≤ a
  short : |(y:ℝ)-x| ≤ 2/3*widthAt n a+8

theorem Aimed.one (h : Aimed n x y a) : 1 ≤ a := (beta_one_le _).trans h.beta_le

theorem Aimed.pos (h : Aimed n x y a) : 0 < a := (beta_pos _).trans_le h.beta_le

theorem Aimed.width (h : Aimed n x y a) : widthAt n a ≤ n :=
  mul_le_of_le_one_right (Nat.cast_nonneg _) (width_mem (by have := h.pos; positivity)).2

theorem Aimed.interior (h : Aimed n x y a) (hn : 96 ≤ n) :
    |(y:ℝ)-x| ≤ 3/4*n := by
  have hn' : 96 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [h.short,h.width,hn']

theorem Aimed.shape :
    ∀ᶠ n : ℕ in atTop, ∀ (x y : ℤ) (a : ℝ), Aimed n x y a → shapeCost n x y ≤ a := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually
    ((spatialWidth_tendsto beta_growth).eventually_ge_atTop 24),eventually_gt_atTop 0]
    with n hn hn' x y a h
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hb : 0 < beta n / (n:ℝ) := div_pos (beta_pos _) hp
  have ha := div_le_div_of_nonneg_right h.beta_le hp.le
  have hw : 24 ≤ widthAt n a := by
    rw [spatialWidth,NNReal.coe_natCast] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left (width_mono hb.le (hb.le.trans ha) ha) hp.le)
  have h₁ : |((y:ℝ)-x)/n| ≤ KPZ.width (a/(n:ℝ)) := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀' hp]
    change _ ≤ widthAt n a
    linarith only [h.short,hw]
  rw [shapeCost,NNReal.coe_natCast,← loss_abs,← le_div_iff₀' hp]
  exact (loss_mono ⟨abs_nonneg _,h₁.trans (width_mem (hb.le.trans ha)).2⟩
    (width_mem (hb.le.trans ha)) h₁).trans (loss_width_le (hb.le.trans ha))

theorem half_rate :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, n ≤ 2*l+1 → 2*l ≤ n+1 →
      beta l ≤ 9/10*beta n := by
  obtain ⟨ρ,hρ⟩ := stationary_slopes
  obtain ⟨V,κ,_,hV,hκ,_,_,_,_,h,_⟩ := theorem_39_1 hρ
  let c := κ*(V:ℝ)^2/24
  have hc : 0 < c := by have := NNReal.coe_pos.mpr hV; unfold c; positivity
  have h' := h.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((h'.eventually (lt_mem_nhds (show 19/20*c < c by linarith))).and
      (h'.eventually (gt_mem_nhds (show c < 21/20*c by linarith))))
  filter_upwards [eventually_ge_atTop (2*N+10)] with n hn l hl hu
  have hn' : 10 ≤ (n:ℝ) := by exact_mod_cast (show 10 ≤ n by omega)
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hu' : 2*(l : ℝ) ≤ n+1 := by exact_mod_cast hu
  have h₁ := (hN n (by omega)).1
  have h₂ := (hN l (by omega)).2
  simp only [Function.comp_apply,NNReal.coe_natCast] at h₁ h₂
  have h₃ := (lt_div_iff₀ (show 0 < (n:ℝ) by linarith)).mp h₁
  have h₄ := (div_lt_iff₀ hl').mp h₂
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by have := beta_pos n; positivity)
  rw [mul_pow]
  linarith only [h₃,h₄,hc,mul_le_mul_of_nonneg_left hn' hc.le,mul_le_mul_of_nonneg_left hu' hc.le]

theorem halves :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ, ∀ a : ℝ, Aimed n x y a →
      ∃ m l : ℕ, m + l = n ∧ 96 ≤ m ∧ 96 ≤ l ∧ n ≤ 3*m ∧ n ≤ 3*l ∧
        ∃ z : ℤ, Aimed m x z (9/10*a) ∧ Aimed l z y (9/10*a) := by
  filter_upwards [half_rate,eventually_ge_atTop 198] with n hr hn x y a ha
  let m := n/2
  let l := n-m
  let z := ⌊((x:ℝ)+y)/2⌋
  have hn₀ : 198 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hd := abs_le.mp ha.short
  have hz₁ : (z:ℝ) ≤ ((x:ℝ)+y)/2 := Int.floor_le _
  have hz₂ : ((x:ℝ)+y)/2 < z+1 := Int.lt_floor_add_one _
  have step (j : ℕ) (hj : n ≤ 2*j+1) (hj' : 2*j ≤ n+1) :
      beta j ≤ 9/10*a ∧ widthAt n a ≤ 2*widthAt j (9/10*a)+1 := by
    have hj₁ : (n:ℝ) ≤ 2*j+1 := by exact_mod_cast hj
    have hj₂ : 2*(j:ℝ) ≤ n+1 := by exact_mod_cast hj'
    have hj₃ : 0 < (j:ℝ) := by linarith
    refine ⟨(hr j hj hj').trans (mul_le_mul_of_nonneg_left ha.beta_le (by norm_num)),?_⟩
    have hh : a/n ≤ 9/10*a/j := (div_le_div_iff₀ hn' hj₃).mpr
      (by linarith only [mul_le_mul_of_nonneg_left hj₂ ha.pos.le,
        mul_le_mul_of_nonneg_left hn₀ ha.pos.le,ha.pos])
    have hp := (div_pos ha.pos hn').le
    have hw := width_mem hp
    have hh' := width_mono hp (hp.trans hh) hh
    unfold widthAt
    linarith only [mul_le_mul_of_nonneg_right hj₁ hw.1,hw.2,
      mul_le_mul_of_nonneg_left hh' hj₃.le]
  have hm := step m (by unfold m;omega) (by unfold m;omega)
  have hl := step l (by unfold l m;omega) (by unfold l m;omega)
  refine ⟨m,l,by unfold l m;omega,by unfold m;omega,by unfold l m;omega,
    by unfold m;omega,by unfold l m;omega,z,⟨hm.1,?_⟩,⟨hl.1,?_⟩⟩
  · exact abs_le.mpr ⟨by linarith only [hd.1,hz₂,hm.2],by linarith only [hd.2,hz₁,hm.2]⟩
  exact abs_le.mpr ⟨by linarith only [hd.1,hz₁,hl.2],by linarith only [hd.2,hz₂,hl.2]⟩

end
end KPZ.EnvelopeBoxes
