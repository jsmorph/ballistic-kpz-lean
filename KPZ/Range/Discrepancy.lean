module

public import KPZ.Range.DiscrepancyMark

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Centered
variable {s : ℝ≥0} {A r ξ q p η ε δ R V U C u a b d D z : ℝ} {ω : Slice} {k n : ℕ}

theorem tests.price {x y : ℤ} (hs : 0 < s) (ha : U*angularWidth s ≤ 1/2)
    (hA : 1 ≤ A) (hr : 1 ≤ r) (hξ : 0 < ξ) (hu : 1 ≤ u)
    (h : tests s A q r ξ (⌊U⌋₊+1) u ω) (hR : 1 ≤ R) (hU : R ≤ U)
    (hx : |(x:ℝ)| ≤ spatialWidth s) (hy : |(y:ℝ)-x| ≤ R*spatialWidth s)
    (hb : B s (y-x) ≤ R*beta s) :
    passageScore x y ω ≠ ⊥ ∧ |(Q0 s x y ω-B s (y-x))/beta s| ≤
      A*adjust r u ((⌊R⌋₊:ℝ)+2)^q*(1+R)^ξ := by
  let D := (⌊R⌋₊:ℝ)+2
  have hD : 1+R ≤ D := by unfold D; linarith [Nat.lt_floor_add_one R]
  have hD' : 1 ≤ D := by linarith
  have hw := spatialWidth_pos hs
  have h₁ := hx.trans (le_mul_of_one_le_left hw.le hD')
  have h₂ : |(y:ℝ)| ≤ D*spatialWidth s := by
    have he := abs_add_le ((y:ℝ)-x) x
    rw [sub_add_cancel] at he
    linarith only [he,hy,hx,mul_le_mul_of_nonneg_right hD hw.le]
  have h₃ : |(y:ℝ)-x| ≤ s/2 := by
    apply (hy.trans (mul_le_mul_of_nonneg_right hU hw.le)).trans
    unfold spatialWidth
    linarith only [mul_le_mul_of_nonneg_left ha s.coe_nonneg]
  let j : Fin (⌊U⌋₊+1) := ⟨⌊R⌋₊,Nat.lt_succ_of_le (Nat.floor_mono hU)⟩
  obtain ⟨hp,he⟩ := h j x y h₁ h₂ h₃
  change |Q0 s x y ω-B s (y-x)| ≤ A*adjust r u D^q*strongCost s ξ (y-x) at he
  refine ⟨hp,?_⟩
  have hβ := beta_pos s
  have h₄ : (1+B s (y-x)/beta s)^ξ ≤ (1+R)^ξ :=
    rpow_le_rpow (add_nonneg zero_le_one (div_nonneg (B_nonneg _ _) hβ.le))
      (add_le_add le_rfl ((div_le_iff₀ hβ).mpr hb)) hξ.le
  have h₅ : 0 ≤ adjust r u D := by have := log_nonneg hD'; unfold adjust; positivity
  rw [abs_div,abs_of_pos hβ,div_le_iff₀ hβ]
  exact he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ hβ.le)
    (by positivity : 0 ≤ A*adjust r u D^q)).trans_eq (by unfold D; ring))

theorem discrepancy :
    ∃ A p : ℝ, 1 ≤ A ∧ 1 ≤ p ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ U : ℝ, 1 ≤ U → ∀ δ : ℝ, 0 < δ → ∀ᶠ s : ℝ≥0 in atTop,
      ∃ (Y : Slice → ℝ) (G : Set Slice), Measurable Y ∧ (∀ ω, 0 ≤ Y ω) ∧
        (∀ u : ℝ, 1 ≤ u → (clocks s).real {ω | u < Y ω} ≤ A*exp (-u)) ∧
        MeasurableSet G ∧ (clocks s).real Gᶜ ≤ δ ∧
        ∀ ω ∈ G, ∀ R : ℝ, 1 ≤ R → R ≤ U → ∀ x y : ℤ,
          |(x:ℝ)| ≤ spatialWidth s → |(y:ℝ)-x| ≤ R*spatialWidth s → B s (y-x) ≤ R*beta s →
          passageScore x y ω ≠ ⊥ ∧
            ((Q0 s x y ω-B s (y-x))/beta s)^2 ≤ ε*(R+(Y ω)^p)+C := by
  obtain ⟨ξ,A,q,r,d,hξ,hξ',hA,hq,hr,hd,h⟩ := strong_uniform
  obtain ⟨p,hp,hp'⟩ := discrepancy_power hA hr hq hξ hξ'
  refine ⟨A*exp 1,p,one_le_mul_of_one_le_of_one_le hA (one_le_exp_iff.mpr zero_le_one),hp,?_⟩
  intro ε hε
  obtain ⟨C,hC,hc⟩ := hp' ε hε
  refine ⟨C,hC,?_⟩
  intro U _ δ hδ
  let n := ⌊U⌋₊+1
  have ht := tendsto_exp_neg_atTop_nhds_zero.const_mul (A*exp 1)
  rw [mul_zero] at ht
  obtain ⟨V,hV,hV'⟩ := ((eventually_ge_atTop 1).and (ht.eventually_lt_const hδ)).exists
  have hl := (tendsto_rpow_atTop hd).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [h,hl.eventually_ge_atTop (adjust r V (n+2)),eventually_gt_atTop 0,
    window_tail.angle_small U (half_pos zero_lt_one)] with s h ht hs ha
  have he (v : ℝ) (hv : 1 ≤ v) (hv' : v ≤ V) :
      (clocks s).real {ω | ¬tests s A q r ξ n v ω} ≤ A*exp (-v) :=
    tests_bound hA hr hv ((add_le_add_left hv' _).trans ht) h
  obtain ⟨Y,hm,hn,hY,hy⟩ := truncated_mark hA (tests s A q r ξ n)
    (measurable_tests _ _ _ _ _ _) he
  refine ⟨Y,{ω | Y ω ≤ V},hm,fun ω => zero_le_one.trans (hn ω),hY,
    measurableSet_le hm measurable_const,?_,?_⟩
  · refine le_trans (measureReal_mono ?_) ((hY V hV).trans hV'.le)
    intro ω hω
    exact (show V < Y ω from lt_of_not_ge hω)
  intro ω hω R hR hU x y hx hy' hb
  obtain ⟨h₀,h₁⟩ := (hy ω hω).price hs ha hA hr hξ (hn ω) hR hU hx hy' hb
  refine ⟨h₀,le_trans (sq_le_sq' (abs_le.mp h₁).1 (abs_le.mp h₁).2) ?_⟩
  exact hc R _ _ hR (hn ω) (by linarith [Nat.cast_nonneg (α := ℝ) ⌊R⌋₊])
    (by linarith only [hR,Nat.floor_le (zero_le_one.trans hR)])

end
end KPZ.Range
