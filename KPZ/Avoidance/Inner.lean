module

public import KPZ.Avoidance.Outer

@[expose] public section

namespace KPZ.Avoidance

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Comparison.Shape Intervals Comparison.Endpoint Comparison.Motion Fields

variable {S : Set ℝ} {T : ℝ≥0} {m q v a d L p : ℝ} {x y : ℤ} {ρ : Timeline}

theorem Ready.inner (h : Ready S T m v ρ) (hm : 2 ≤ m) (hs : Small m v)
    (hv : Cone v) (hmv : 2*v ≤ (v-q)*m) (hq : q < v)
    (ha : a ∈ S) (hd : d ∈ S) (ht : d ≤ T)
    (hx : Route 0 a 0 x ρ) (hy : reaches false (ρ (0,T)) 0 y)
    (hl : 2*m ≤ d-a) (hz : |(y:ℝ)-x| ≤ q*(d-a)) :
    reaches false (ρ (a,d)) x y ∧ passage a d x y ρ ≤ bill q (d-a) ((y:ℝ)-x) + (d-a)^(2/3:ℝ) := by
  let i := ⌈a⌉₊
  let j := ⌊d⌋₊
  have hi : a ≤ (i:ℝ) := Nat.le_ceil _
  have hi₀ : a ≤ d := by linarith
  have hj : (j:ℝ) ≤ d := Nat.floor_le (hx.time.trans hi₀)
  have hi' : (i:ℝ) < a+1 := Nat.ceil_lt_add_one hx.time
  have hj' : d < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hL : 0 < d-a := by linarith
  have hij : (i:ℝ) < j := by linarith
  have hp : 0 < (j:ℝ)-i := sub_pos.mpr hij
  have hu : m ≤ (j:ℝ)-i := by linarith
  have h₀ : (j:ℝ)-i ≤ d-a := by linarith
  have H := h.pairs i j (by linarith) (by linarith)
    x y (h.site ha (hi₀.trans ht) hx) (h.bound y hy)
  have hz' : |((y:ℝ)-x)/((j:ℝ)-i)| ≤ v := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [hz,hmv,mul_le_mul_of_nonneg_left (show m ≤ d-a by linarith)
      (sub_nonneg.mpr hq.le),mul_le_mul_of_nonneg_left (show d-a-2 ≤ (j:ℝ)-i by linarith)
      hv.pos.le]
  obtain ⟨hw,hc⟩ := AccuratePair.iff.mp (H.inside (by rwa [span hij.le]) (by rwa [span hij.le]))
  have he : passage i j x y ρ ≤ bill v ((j:ℝ)-i) ((y:ℝ)-x)+((j:ℝ)-i)^(3/5:ℝ) := by
    rw [passage,bill_inside hz',← span hij.le]
    exact (sub_le_iff_le_add'.mp (abs_le.mp hc).2)
  obtain ⟨hr,hw'⟩ := h.coherent.extend ha (h.grid.nat i) (h.grid.nat j) hd hi hij.le hj hw
  refine ⟨hr,?_⟩
  obtain ⟨p,hp',hp''⟩ := hv.bill_line hp ((y:ℝ)-x)
  rw [hp''] at he
  have hP := hv.bill_support hp' hL ((y:ℝ)-x)
  have hz₀ : |((y:ℝ)-x)/(d-a)| ≤ q := by rwa [abs_div,abs_of_pos hL,div_le_iff₀ hL]
  rw [bill_inside (hz₀.trans hq.le)] at hP
  rw [bill_inside hz₀]
  have hcost : dual p * (d-a-((j:ℝ)-i)) + ((j:ℝ)-i)^(3/5:ℝ) ≤ (d-a)^(2/3:ℝ) := by
    apply le_trans _ (hs _ hl)
    rw [mul_add]
    refine add_le_add (mul_le_mul (dual_le hp') (by linarith) (sub_nonneg.mpr h₀)
      (zero_le_one.trans (margin_ge hv))) ?_
    exact (rpow_le_rpow hp.le (by linarith : (j:ℝ)-i ≤ 2*(d-a)) (by norm_num : (0:ℝ) ≤ 3/5)).trans
      (le_mul_of_one_le_left (by positivity) (margin_ge hv))
  linarith only [he,hw',passage_le hi x x ρ,passage_le hj y y ρ,hP,hcost]

theorem transfer (hq : Cone q) (hv : Cone v) (hqv : q < v) :
    ∀ᶠ m : ℝ in atTop, ∀ {S T ρ}, Ready S T m v ρ → Bounds S T (2*m) q ρ := by
  filter_upwards [eventually_ge_atTop 2,small hq,small hv,
    eventually_ge_atTop (2*v/(v-q))] with m hm hs hs' hm' S T ρ h
  exact ⟨h.grid,h.coherent,fun ha hd ht hx hr _ hL hl _ hp =>
    h.outer (by linarith) hs ha hd ht hx hr hL hl hp,
    fun ha hd ht hx hr hl hz => h.inner hm hs' hv
      ((div_le_iff₀' (sub_pos.mpr hqv)).mp hm') hqv ha hd ht hx hr hl hz⟩

end
end KPZ.Avoidance
