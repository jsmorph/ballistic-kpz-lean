module

public import KPZ.Avoidance.Grid

@[expose] public section

namespace KPZ.Avoidance

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Comparison.Shape Intervals Comparison.Endpoint Comparison.Motion Fields

variable {S : Set ℝ} {T : ℝ≥0} {m q v a d L p : ℝ} {x y : ℤ} {ρ : Timeline}

def margin (q : ℝ) := speed + incline q + 1

theorem margin_ge (hq : Cone q) : 1 ≤ margin q := by
  unfold margin
  linarith only [speed_pos,hq.incline_nonneg]

theorem dual_le (hp : |p| ≤ incline q) : dual p ≤ margin q := by
  have h := (abs_le.mp (dual_lipschitz p 0)).2
  rw [dual_zero,sub_zero] at h
  unfold margin
  linarith only [hp,h]

def Small (m q : ℝ) :=
  ∀ L : ℝ, 2*m ≤ L → margin q*(2+(2*L)^(3/5:ℝ)) ≤ L^(2/3:ℝ)

theorem small (hq : Cone q) : ∀ᶠ m : ℝ in atTop, Small m q := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (smaller (A := margin q * (2+2^(3/5:ℝ)))
    (show (0:ℝ) < 1 by norm_num) (by norm_num : (3/5:ℝ) < 2/3))
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 1] with m hm hm' L hL
  have hL' : 1 ≤ L := by linarith
  have hl := hK L (by linarith)
  rw [one_mul] at hl
  apply le_trans _ hl.le
  rw [mul_rpow (by norm_num) (zero_le_one.trans hL'),mul_assoc (margin q)]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [one_le_rpow hL' (by norm_num : (0:ℝ) ≤ 3/5)])
    (zero_le_one.trans (margin_ge hq))

theorem Ready.outer (h : Ready S T m v ρ) (hm : 1 ≤ m) (hs : Small m q)
    (ha : a ∈ S) (hd : d ∈ S) (ht : d ≤ T)
    (hx : Route 0 a 0 x ρ) (hr : Route a d x y ρ)
    (hL : 2*m ≤ L) (hl : d-a ≤ L) (hp : |p| ≤ incline q) :
    (speed-dual p)*(d-a) + p*((y:ℝ)-x) ≤ passage a d x y ρ + L^(2/3:ℝ) := by
  let i := ⌊a⌋₊
  let j := ⌈d⌉₊
  have hi : (i:ℝ) ≤ a := Nat.floor_le hx.time
  have hj : d ≤ (j:ℝ) := Nat.le_ceil d
  have hi' : a < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hj' : (j:ℝ) < d+1 := Nat.ceil_lt_add_one (hx.time.trans hr.time)
  have hd₀ := hr.time
  have hij : (i:ℝ) ≤ j := hi.trans (hd₀.trans hj)
  have hiy := (hx.append hr h.coherent h.grid.zero ha hd).1
  have H := h.pairs i j (by linarith) (by linarith)
    x y (h.site ha (hd₀.trans ht) hx) (h.site hd ht hiy)
  obtain ⟨hw,hw'⟩ := h.coherent.extend (h.grid.nat i) ha hd (h.grid.nat j) hi hd₀ hj hr.path
  obtain ⟨k,hk⟩ := hw.exists
  change passageScore x y (ρ (i,j)) = ↑k at hk
  have he := (dual_bound p ((y:ℝ)-x) (Nat.cast_nonneg (α:=ℝ) k)).trans
    (mul_le_mul_of_nonneg_left (H.quick k hk) (dual_pos p).le)
  have hi₀ := passage_le hi x x ρ
  have hj₀ := passage_le hj y y ρ
  rw [passage,Q0,score0_eq hk,span hij] at hw'
  rw [span hij] at he
  have he' : dual p * ((j:ℝ)-i-(d-a)+(max m ((j:ℝ)-i))^(3/5:ℝ)) ≤ L^(2/3:ℝ) := by
    have hL' : 0 < L := by linarith
    refine le_trans (b := dual p * (2+(2*L)^(3/5:ℝ))) (mul_le_mul_of_nonneg_left ?_ (dual_pos p).le)
      ((mul_le_mul_of_nonneg_right (dual_le hp) (by positivity)).trans (hs L hL))
    refine add_le_add (by linarith) (rpow_le_rpow (le_max_of_le_left (by linarith)) ?_ (by norm_num))
    exact max_le (by linarith) (by linarith)
  linarith only [he,he',hw',hi₀,hj₀]

end
end KPZ.Avoidance
