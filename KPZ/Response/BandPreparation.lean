module

public import KPZ.Response.BandWindows

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

open Calibration Fields

def radius (t : ℝ≥0) : ℕ := ⌊spatialWidth t⌋₊
def inner (t : ℝ≥0) (c : ℤ) := window c (radius t)
def outer (t : ℝ≥0) (c : ℤ) := window c (4*radius t)

structure Prepared (t : ℝ≥0) (u v : ℝ) (c : ℤ) (S : Set ℝ) (m ξ C : ℝ) where
  H : ℝ
  L : ℝ
  threshold : 2*m*beta t ≤ H
  feasible : H ≤ L
  size : L ≤ C*beta t
  change : Addition (rectangle u v (inner t c)) (high u v (inner t c) H)
  density : (law.prod noiseLaw).map change.act ≤ ENNReal.ofReal C • law
  good : Set Input
  measurable : MeasurableSet good
  localTest : Depends (rectangle u v (outer t c)) (change.passes good)
  test : law.real (change.passes good)ᶜ ≤ ξ
  output : ∀ y ∈ good, y ∈ high u v (inner t c) H ∧
    Margin S (outer t c) u v (spatialWidth t) L y ∧
    y ∉ separated u v (column c (radius t)) (radius t) (H-m*beta t)

variable {S : Set ℝ} {u m ξ H η B q C D F : ℝ} {k : ℕ} {t s : ℝ≥0} {c : ℤ}

private theorem package (hs : 0 < s) (hst : s ≤ t) (hq : 0 < q) (hB : 1 ≤ B)
    (hη : 4*η ≤ ξ) (hH : 2*m*beta t ≤ H) (hl : H ≤ k*beta s)
    (hw : 5*B*k*spatialWidth s ≤ q*spatialWidth t)
    (h : Forcing u (row u s k) (outer t c) c (radius t) (column c (radius t))
      (upper S (outer t c) u s B q k)ᶜ H (H-m*beta t) η (C*k)) :
    Nonempty (Prepared t u (row u s k) c S m ξ (max (B*k) (exp (C*k)))) := by
  have hb := beta_pos s
  have hB' := zero_lt_one.trans_le hB
  have hl' : H ≤ B*k*beta s := by
    rw [mul_assoc]
    exact hl.trans (le_mul_of_one_le_left (by positivity) hB)
  have hu := (mul_le_mul_of_nonneg_left (beta_mono hs hst) (show 0 ≤ B*k by positivity)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ (exp (C*k))) (beta_pos t).le)
  refine ⟨H,B*k*beta s,hH,hl',hu,h.change,h.density.trans (Measure.le_iff'.mpr fun _ =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _),h.good,h.measurable,
    h.localTest,h.test.trans hη,?_⟩
  intro y hy
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h.success hy
  exact ⟨h₁,margin (not_not.mp h₂) hs hq hw,h₃⟩

private theorem loops_fit {K : ℝ} (hK : 0 < K) (hd : K+1 ≤ D) (hk : 1 ≤ k)
    (hw : spatialWidth t = D*k*spatialWidth s) (hs : 1 ≤ spatialWidth s) :
    K*spatialWidth s ≤ radius t := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ : K+1 ≤ D*k :=
    hd.trans (le_mul_of_one_le_right (by linarith) hk')
  have h₂ := mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hs)
  unfold radius
  rw [hw]
  linarith [Nat.lt_floor_add_one (D*k*spatialWidth s)]

theorem prepare (hm : 1 ≤ m) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∃ b : ℝ, 0 < b ∧ b ≤ t/2 ∧
      ∀ (u : ℝ) (c : ℤ) (S : Set ℝ), S.Countable → Nonempty (Prepared t u (u+b) c S m ξ C) := by
  let _ : Nonempty Shift := ⟨⟨0,by simp⟩⟩
  let η := ξ/4
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := by unfold η; linarith
  have hj : 0 < (Fintype.card Shift:ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨C,K,hC,hK,hloop⟩ := uniform_loops
  obtain ⟨B,q,hB,hq,hE⟩ := estimate (a := C+1) (by positivity)
  let D := max (K+2) (5*B/q)
  have hD : 2 ≤ D := by unfold D; exact le_max_of_le_left (by linarith)
  have hD₁ : K+1 ≤ D := by unfold D; exact le_max_of_le_left (by linarith)
  have hD₂ : 5*B ≤ q*D := (div_le_iff₀' hq).mp (le_max_right _ _)
  obtain ⟨W,δ,hW,hδ,hpanel⟩ := choose_panel hD
  obtain ⟨F,hF,hsmall⟩ := small_high (m := m)
    (ε := η/(Fintype.card Shift:ℝ)^2 * exp (-1)) (by positivity)
  have hchange := force_eventually (J := Shift) hη hη' hC (zero_lt_one.trans_le hm) hW hδ F
  obtain ⟨k,hk,he,hf⟩ := ((eventually_ge_atTop 1).and
    ((hE (4*D) (by linarith)).and hchange)).exists
  refine ⟨max (B*k) (exp (C*k)),lt_max_of_lt_right (exp_pos _),?_⟩
  have hwidth := (spatialWidth_tendsto beta_growth).eventually_ge_atTop 1
  filter_upwards [hpanel k hk _ (hloop.and hwidth)] with t ht
  obtain ⟨s,⟨hl,hs'⟩,hs,hst,hw,hb,h₀⟩ := ht
  have hs₀ := zero_lt_one.trans_le hs
  have hs₁ := NNReal.coe_pos.mpr hs₀
  have hk₀ : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  refine ⟨k*(s:ℝ),by positivity,by linarith,?_⟩
  intro u c S hS
  have hu : u ≤ row u s k := le_add_of_nonneg_right (by positivity)
  have hv : row u s k ≤ u+t := by unfold row; linarith [t.coe_nonneg]
  have h₁ := hl (radius t) (loops_fit hK hD₁ hk hw hs') u c k
  have h₂ := hsmall t (hs.trans hst) u (row u s k) hu hv c
  have ho (x : ℤ) (hx : x ∈ outer t c) : |(x:ℝ)-c| ≤ 4*D*k*spatialWidth s := by
    have h := outer_bound (spatialWidth_pos (hs₀.trans_le hst)).le c hx
    rw [hw] at h
    linarith only [h]
  have h₃ := he s hs (beta_one_le _) hs' u S hS c (outer t c) ho
  have h₄ : Depends (rectangle u (row u s k) (outer t c)) (upper S (outer t c) u s B q k)ᶜ :=
    fun _ _ h => not_congr (upper_depends h)
  obtain ⟨H,hH,hH',⟨hf'⟩⟩ := hf hu (inner_subset c (radius t)) (column_subset c (radius t))
    h₄ h₃ _ _ (beta_pos t) h₀ h₂ h₁
  have hw' : 5*B*k*spatialWidth s ≤ q*spatialWidth t := by
    rw [hw]
    linarith only [mul_le_mul_of_nonneg_right hD₂
      (show 0 ≤ k*spatialWidth s from mul_nonneg hk₀.le (zero_le_one.trans hs'))]
  exact package hs₀ hst hq hB (by unfold η; linarith)
    ((mul_le_mul_of_nonneg_right hF (beta_pos t).le).trans hH) hH' hw' hf'

end Band

end Coordinates

end Response

end
end KPZ
