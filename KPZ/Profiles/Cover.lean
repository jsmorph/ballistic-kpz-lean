module

public import KPZ.Profiles.Tall

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

theorem window_iff (hR : 0 ≤ R) : x ∈ window 0 ⌊R⌋₊ ↔ |(x:ℝ)| ≤ R := by
  rw [mem_window,sub_zero,Nat.le_floor_iff hR,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem window_size (hR : 0 ≤ R) :
    ((window 0 ⌊R⌋₊).card : ℝ) ≤ 2*R+1 := by
  rw [window_card]
  push_cast
  gcongr
  exact Nat.floor_le hR

theorem cover (hD : 0 < D) (hL : 0 < L) (ht : 0 < t)
    (hw : spatialWidth s ≤ L*spatialWidth t)
    (hm : 0 < m) (h₁ : spatialWidth t ≤ 2*m) (h₂ : (m:ℝ) ≤ 2*spatialWidth t)
    (hx : |(x:ℝ)| ≤ D*spatialWidth s) :
    ∃ j ∈ window 0 ⌊2*D*L+1⌋₊, ∃ i ∈ window 0 ⌊2*spatialWidth t⌋₊, i + j*m = x := by
  let i := x % (m:ℤ)
  let j := x / (m:ℤ)
  have he : i + j*m = x := Int.emod_add_ediv_mul _ _
  have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
  have hm'' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hi : |(i:ℝ)| ≤ m := by
    rw [← Int.cast_abs,abs_of_nonneg (Int.emod_nonneg _ hm'.ne')]
    exact_mod_cast (Int.emod_lt_of_pos x hm').le
  refine ⟨j,(window_iff (by positivity)).mpr ?_,i,(window_iff
    (mul_nonneg (by norm_num) (spatialWidth_pos ht).le)).mpr (hi.trans h₂),he⟩
  have hj : (j:ℝ)*m = x-i := by exact_mod_cast eq_sub_of_add_eq' he
  apply le_of_mul_le_mul_right _ hm''
  rw [← abs_of_pos hm'',← abs_mul,hj,abs_of_pos hm'']
  have hx' := (hx.trans (mul_le_mul_of_nonneg_left hw hD.le)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hL.le) hD.le)
  linarith only [hi,hx',abs_sub (x:ℝ) (i:ℝ)]

theorem tall_cover (hρ : StationarySlopes ρ) (hD : 0 < D) (hL : 0 < L)
    (ht : 0 < t) (hts : t ≤ s) (ha : 0 < a)
    (hw : spatialWidth s ≤ L*spatialWidth t)
    (hm : 0 < m) (h₁ : spatialWidth t ≤ 2*m) (h₂ : (m:ℝ) ≤ 2*spatialWidth t)
    (hc : b ≤ a/2*beta s) {e : ℝ} (he : 0 ≤ e)
    (hE : (ρ : Measure Profile).real {w | b < excursion (window 0 ⌊2*spatialWidth t⌋₊) w} ≤ e) :
    (ρ : Measure Profile).real (tall s D a) ≤
      (4*D*L+3)*((2*D*L+1)*c ρ m / (a/2*beta t) + e) := by
  let I := window 0 ⌊2*D*L+1⌋₊
  let E := {w | b < excursion (window 0 ⌊2*spatialWidth t⌋₊) w}
  let J (j : ℤ) := {w | a/2*beta t < |value (j*m) w|} ∪ (shift (j*m) ⁻¹' E)
  have hsub : tall s D a ⊆ ⋃ j ∈ I, J j := by
    rintro w ⟨x,hx,hx'⟩
    obtain ⟨j,hj,i,hi,rfl⟩ := cover hD hL ht hw hm h₁ h₂ hx
    refine Set.mem_iUnion₂.mpr ⟨j,hj,?_⟩
    rw [value_add] at hx'
    rcases lt_or_ge (a/2*beta t) |value (j*m) w| with h|h
    · exact Or.inl h
    right
    change b < excursion _ _
    unfold value at hx' h
    have hu := (abs_add_le _ _).trans (add_le_add (pin_le_excursion hi (shift (j*m) w)) h)
    have ht' := mul_le_mul_of_nonneg_left (beta_mono ht hts) ha.le
    linarith only [hx',hc,hu,ht']
  have he' : MeasurableSet E := measurableSet_lt measurable_const
    (excursion_continuous _).measurable
  have hpos := beta_pos t
  have hm' := c_nonneg ρ m
  have hJ (j : ℤ) (hj : j ∈ I) : (ρ : Measure Profile).real (J j) ≤
      (2*D*L+1)*c ρ m / (a/2*beta t) + e := by
    apply (measureReal_union_le _ _).trans
    rw [(hρ.translation _).measureReal_preimage he'.nullMeasurableSet]
    refine add_le_add ((multiple_tail hρ j m (by positivity)).trans ?_) hE
    have hj' : |(j:ℝ)| ≤ 2*D*L+1 := (window_iff (by positivity)).mp hj
    gcongr
  apply ((measureReal_mono (μ := (ρ : Measure Profile)) hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)).trans
  apply (Finset.sum_le_sum hJ).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (window_size (show 0 ≤ 2*D*L+1 by positivity)).trans_eq (by ring)

end
end KPZ.Profiles
