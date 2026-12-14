module

public import KPZ.Fields.Comparisons

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Equilibrium Intervals

variable {π : ProbabilityMeasure Profile} {n m : ℕ} {t : ℝ≥0}

theorem excursion_mono {A B : Box} (h : A ⊆ B) (y : Profile) :
    excursion A y ≤ excursion B y :=
  excursion_le (excursion_nonneg _ _) fun _ hj => pin_le_excursion (h hj) _

theorem excursion_window_mono (h : n ≤ m) (y : Profile) :
    excursion (window 0 n) y ≤ excursion (window 0 m) y :=
  excursion_mono (fun _ hj => mem_window.mpr ((mem_window.mp hj).trans h)) y

theorem excursion_add (n m : ℕ) (y : Profile) :
    excursion (window 0 (n+m)) y ≤ excursion (window 0 n) y +
      excursion (window 0 m) (shift n y) + excursion (window 0 m) (shift (-n) y) := by
  have h0 := excursion_nonneg (window 0 n) y
  have h1 := excursion_nonneg (window 0 m) (shift n y)
  have h2 := excursion_nonneg (window 0 m) (shift (-n) y)
  apply excursion_le (by linarith)
  intro j hj
  have haux (x : ℤ) (hx : x ∈ window 0 n) (hd : j-x ∈ window 0 m) :
      |(pin y j : ℝ)| ≤ excursion (window 0 n) y + excursion (window 0 m) (shift x y) := by
    have he := pin_le_excursion hd (shift x y)
    rw [pin_shift,sub_add_cancel,Int.cast_sub] at he
    have h := abs_add_le (pin y x : ℝ) ((pin y j : ℝ) - pin y x)
    rw [add_sub_cancel] at h
    exact h.trans (add_le_add (pin_le_excursion hx y) he)
  simp only [mem_window,sub_zero] at hj
  by_cases h : j ∈ window 0 n
  · linarith [pin_le_excursion h y]
  simp only [mem_window,sub_zero] at h
  rcases le_total 0 j with hj'|hj'
  · exact (haux n (by simp) (by rw [mem_window]; omega)).trans (le_add_of_nonneg_right h2)
  · exact (haux (-n) (by simp) (by rw [mem_window]; omega)).trans
      (add_le_add (le_add_of_nonneg_right h1) le_rfl)

theorem excursion_base (hn : n < cellSize t) (y : Profile) :
    excursion (window 0 n) y ≤ excursion (base t) y + excursion (base t) (reflect 0 y) := by
  have h1 := excursion_nonneg (base t) y
  have h2 := excursion_nonneg (base t) (reflect 0 y)
  apply excursion_le (add_nonneg h1 h2)
  intro j hj
  simp only [mem_window,sub_zero] at hj
  have hm (i : ℤ) (hi : 0 ≤ i) (h : i.natAbs ≤ n) : i ∈ base t := by
    simp only [base,cell,Finset.mem_Ico,zero_mul,zero_add]
    omega
  rcases le_total 0 j with hj'|hj'
  · exact (pin_le_excursion (hm _ hj' hj) y).trans (le_add_of_nonneg_right h2)
  · have he := pin_le_excursion (hm (-j) (by omega) (by omega)) (reflect 0 y)
    rw [pin_reflect,neg_neg] at he
    exact he.trans (le_add_of_nonneg_left h1)

def meanExcursion (π : ProbabilityMeasure Profile) (n : ℕ) : ℝ :=
  ∫ y, excursion (window 0 n) y ∂(π : Measure Profile)

theorem meanExcursion_nonneg (π : ProbabilityMeasure Profile) (n : ℕ) :
    0 ≤ meanExcursion π n := integral_nonneg (fun _ => excursion_nonneg _ _)

theorem meanExcursion_mono (hπ : StationarySlopes π) : Monotone (meanExcursion π) :=
  fun _ _ h => integral_mono (excursion_integrable hπ _) (excursion_integrable hπ _)
    (excursion_window_mono h)

theorem meanExcursion_add (hπ : StationarySlopes π) (n m : ℕ) :
    meanExcursion π (n+m) ≤ meanExcursion π n + 2*meanExcursion π m := by
  have hi := excursion_integrable hπ (window 0 n)
  have hi' := excursion_integrable hπ (window 0 m)
  have h1 := (hπ.translation n).integrable_comp_of_integrable hi'
  have h2 := (hπ.translation (-n)).integrable_comp_of_integrable hi'
  have hs (a : ℤ) := integral_preserving (hπ.translation a)
    (excursion_continuous (window 0 m)).measurable
  unfold meanExcursion
  apply (integral_mono (excursion_integrable hπ _) ((hi.add h1).add h2)
    (excursion_add n m)).trans
  rw [integral_add' (hi.add h1) h2,integral_add' hi h1]
  simp only [Function.comp_apply,hs]
  exact le_of_eq (by ring)

theorem meanExcursion_zero (π : ProbabilityMeasure Profile) : meanExcursion π 0 = 0 := by
  have he (y : Profile) : excursion (window 0 0) y = 0 := by
    refine le_antisymm (excursion_le le_rfl ?_) (excursion_nonneg _ _)
    intro i hi
    simp at hi
    simp [hi]
  simp [meanExcursion,he]

theorem meanExcursion_mul (hπ : StationarySlopes π) (k n : ℕ) :
    meanExcursion π (k*n) ≤ 2*k*meanExcursion π n := by
  induction k with
  | zero => simp [meanExcursion_zero]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.cast_succ]
    linarith [meanExcursion_add hπ (k*n) n]

theorem meanExcursion_base (hπ : StationarySlopes π) (hn : n < cellSize t) :
    meanExcursion π n ≤ 2 * ∫ y, excursion (base t) y ∂(π : Measure Profile) := by
  have hi := excursion_integrable hπ (base t)
  have h1 := (hπ.reflection 0).integrable_comp_of_integrable hi
  apply (integral_mono (excursion_integrable hπ _) (hi.add h1) (excursion_base hn)).trans
  rw [integral_add' hi h1]
  simp only [Function.comp_apply,
    integral_preserving (hπ.reflection 0) (excursion_continuous (base t)).measurable,two_mul]
  exact le_rfl


def tileSize (t : ℝ≥0) := max 1 (cellSize t - 1)

theorem tile_cover (t : ℝ≥0) : spatialWidth t ≤ 2*(tileSize t : ℝ) := by
  have h : cellSize t ≤ 2*tileSize t := by unfold tileSize; omega
  exact (Nat.le_ceil (spatialWidth t)).trans (by exact_mod_cast h)

theorem mean_tile (hπ : StationarySlopes π) (hk : LocalKernel 0.99) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t → meanExcursion π (tileSize t) ≤ C * beta t := by
  obtain ⟨D,hD,hc⟩ := cell_cost hk
  obtain ⟨T,hT⟩ := eventually_atTop.1 hc
  let N := ⌈(T : ℝ)⌉₊ + 1
  let C := meanExcursion π N + 8*D
  have hN := meanExcursion_nonneg π N
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro t ht
  have ht' := zero_lt_one.trans_le ht
  by_cases hs : tileSize t ≤ N
  · exact (meanExcursion_mono hπ hs).trans (le_trans (by unfold C; linarith : meanExcursion π N ≤ C)
      (le_mul_of_one_le_right hC.le (beta_one_le _)))
  have hT' : T ≤ t := by
    by_contra! h
    have hu : cellSize t ≤ ⌈(T : ℝ)⌉₊ :=
      Nat.ceil_mono ((spatialWidth_le _).trans (NNReal.coe_le_coe.mpr h.le))
    unfold tileSize N at hs
    omega
  have hm : tileSize t < cellSize t := by unfold tileSize N at *; omega
  obtain ⟨Y,B,hY⟩ := hT t hT'
  apply (meanExcursion_base hπ hm).trans
  have hb := hY.excursion_mean hπ ht'
  unfold C
  linarith [mul_nonneg hN (beta_pos t).le]

theorem mean_window (hπ : StationarySlopes π) (hk : LocalKernel 0.99) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ R : ℝ, 0 ≤ R →
      meanExcursion π ⌊R*spatialWidth t⌋₊ ≤ C*(R+1)*beta t := by
  obtain ⟨C,hC,h⟩ := mean_tile hπ hk
  refine ⟨4*C,by positivity,?_⟩
  intro t ht R hR
  let k := ⌈2*R⌉₊
  have hβ := beta_pos t
  have hw := spatialWidth_pos (zero_lt_one.trans_le ht)
  have hr : ⌊R*spatialWidth t⌋₊ ≤ k * tileSize t := by
    have hc : R*spatialWidth t ≤ ((k * tileSize t : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      apply (mul_le_mul_of_nonneg_left (tile_cover t) hR).trans
      rw [← mul_assoc,mul_comm R]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    exact_mod_cast (Nat.floor_le (mul_nonneg hR hw.le)).trans hc
  have hk : (k : ℝ) < 2*R+1 := Nat.ceil_lt_add_one (by positivity)
  calc
    _ ≤ meanExcursion π (k*tileSize t) := meanExcursion_mono hπ hr
    _ ≤ 2*k*meanExcursion π (tileSize t) := meanExcursion_mul hπ k _
    _ ≤ 2*(2*(R+1))*(C*beta t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
        (h t ht) (meanExcursion_nonneg _ _) (by positivity)
    _ = _ := by ring

end
end KPZ.Fields
