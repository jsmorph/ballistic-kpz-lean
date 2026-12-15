module

public import KPZ.Avoidance.Local

@[expose] public section

namespace KPZ.Avoidance

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Comparison.Shape Intervals Comparison.Endpoint Comparison.Motion

variable {S : Set ℝ} {t m a d e f L q b v s c : ℝ} {ρ : Timeline}
  {i j k x y : ℤ}

def Avoids (S : Set ℝ) (t a b L : ℝ) (ρ : Timeline) : Prop :=
  ∀ ⦃i j k : ℤ⦄ ⦃e f : ℝ⦄, |(i:ℝ)| ≤ a*t →
    Portion S 0 t e f 0 i j k 0 ρ → L ≤ f-e → |(k:ℝ)-j| ≤ b*(f-e)

theorem Avoids.mono (h : Avoids S t a b L ρ) {D : ℝ} (hd : L ≤ D) :
    Avoids S t a b D ρ :=
  fun ⦃_ _ _ _ _⦄ hx hp hl => h hx hp (hd.trans hl)

theorem full (hab : a ≤ b) : Avoids S t a b t ρ := by
  intro i j k e f hx hp hl
  have h₀ : 0 = e := by linarith only [hp.before.time,hp.after.time,hl]
  have ht : f = t := by linarith only [hp.before.time,hp.after.time,hl]
  rw [← (hp.before.at_equal h₀).1,(hp.after.at_equal ht).1,ht,← h₀,sub_zero,
    Int.cast_zero,sub_zero]
  exact hx.trans (mul_le_mul_of_nonneg_right hab (by linarith only [hp.time,ht,h₀]))

theorem smaller {A C u v : ℝ} (hC : 0 < C) (hu : u < v) :
    ∀ᶠ t : ℝ in atTop, A*t^u < C*t^v := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hu)).eventually_gt_atTop (A/C),
    eventually_gt_atTop 0] with t h ht
  have hv : t^v = t^(v-u)*t^u := by rw [← rpow_add ht]; ring_nf
  rw [hv,← mul_assoc]
  exact mul_lt_mul_of_pos_right ((div_lt_iff₀' hC).mp h) (by positivity)

theorem step (hv : Cone v) (hvb : v < b) (hb : b ≤ q) (hq : Cone q)
    (hd : deriv loss v < deriv loss b) :
    ∀ᶠ L : ℝ in atTop, ∀ {S t m ρ}, Bounds S t m q ρ → m ≤ L → L ≤ t →
      Avoids S t a v L ρ → Avoids S t a b (L^(3/4:ℝ)) ρ := by
  obtain ⟨c,hc,hg⟩ := excess hv hvb hb hq hd
  have hh := smaller (A := 4*(3:ℝ)^(2/3:ℝ)) hc (by norm_num : (2/3:ℝ) < 3/4)
  filter_upwards [hh,eventually_ge_atTop 1] with L hh hL S t m ρ h hm ht ha i j k e f hi hp hl
  by_cases hl' : L ≤ f-e
  · exact (ha hi hp hl').trans (mul_le_mul_of_nonneg_right hvb.le (sub_nonneg.mpr hp.time.le))
  obtain ⟨u,hu,d,hd',hu₀,hu₁,hd₀,hd₁,h₁,h₂⟩ :=
    h.grid.enlarge hp.before.time hp.after.time hL ht (le_of_not_ge hl')
  obtain ⟨x,y,hx,hy⟩ := enclose h.grid h.coherent hp hu hd' hu₀ hu₁ hd₀ hd₁
  by_contra! bad
  have hc₀ := h.compare hq hv (hvb.le.trans hb) hg (hm.trans h₁) hx hy
    (ha hi hx h₁) bad.le
  have hL₀ := zero_lt_one.trans_le hL
  have hr := rpow_le_rpow (sub_nonneg.mpr hx.time.le) h₂ (by norm_num : (0:ℝ) ≤ 2/3)
  rw [mul_rpow (by norm_num) hL₀.le] at hr
  linarith only [hc₀,hh,hr,mul_le_mul_of_nonneg_left hl hc.le]

theorem iterate (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ q) (hq : Cone q)
    (hd : deriv loss a < deriv loss b) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {S m ρ}, Bounds S t m q ρ → m ≤ t^((3/4:ℝ)^n) →
      Avoids S t a b (t^((3/4:ℝ)^n)) ρ := by
  induction n generalizing b with
  | zero =>
    simp only [pow_zero,rpow_one]
    exact Eventually.of_forall fun _ _ _ _ _ _ => full hab.le
  | succ n ih =>
    obtain ⟨r,hr,hr',hd₁,hd₂⟩ := intermediate ha hab (hb.trans_lt hq.lt) hd
    have h₀ : Cone r := ⟨ha.trans_lt hr,(hr'.trans_le hb).trans hq.lt⟩
    have hu := (tendsto_rpow_atTop (by positivity : 0 < (3/4:ℝ)^n)).eventually
      (step (a := a) h₀ hr' hb hq hd₂)
    filter_upwards [ih hr (hr'.le.trans hb) hd₁,hu,eventually_ge_atTop 1] with
      t ih hu ht S m ρ h hm
    have hv : (3/4:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hl := rpow_le_rpow_of_exponent_le ht hv
    rw [rpow_one] at hl
    have hL : m ≤ t^((3/4:ℝ)^n) := hm.trans (rpow_le_rpow_of_exponent_le ht
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)))
    rw [pow_succ,rpow_mul (zero_le_one.trans ht)]
    exact hu h hL hl (ih h hL)

theorem Bounds.eventually_avoids (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ q) (hq : Cone q)
    (hd : deriv loss a < deriv loss b) (hs : 0 < s) :
    ∀ᶠ t : ℝ in atTop, ∀ {S ρ}, Bounds S t (t^(s/2)) q ρ → Avoids S t a b (t^s) ρ := by
  by_cases h₁ : 1 ≤ s
  · filter_upwards [eventually_ge_atTop 1] with t ht S ρ _
    exact (full hab.le).mono (by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le ht h₁)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  have hex : ∃ n : ℕ, (3/4:ℝ)^n ≤ s := (hp.eventually (ge_mem_nhds hs)).exists
  have hn := Nat.find_spec hex
  have hmin : ∀ {m}, m < Nat.find hex → ¬ (3/4:ℝ)^m ≤ s := fun h => Nat.find_min hex h
  have hb₀ : s/2 ≤ (3/4:ℝ)^Nat.find hex := by
    generalize h : Nat.find hex = k at *
    cases k with
    | zero => norm_num; linarith
    | succ k =>
      have hk := not_le.mp (hmin (Nat.lt_succ_self k))
      rw [pow_succ]
      linarith
  filter_upwards [iterate ha hab hb hq hd (Nat.find hex),eventually_ge_atTop 1] with t hi ht S ρ h
  exact (hi h (rpow_le_rpow_of_exponent_le ht hb₀)).mono (rpow_le_rpow_of_exponent_le ht hn)

end
end KPZ.Avoidance
