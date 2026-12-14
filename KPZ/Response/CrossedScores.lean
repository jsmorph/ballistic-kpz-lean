module

public import KPZ.Response.ExpandedWidth
public import KPZ.Response.GradientVariation

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration Fields

variable {n ℓ : ℕ} {C c u : ℝ}

theorem expanded_affordable (hk : LocalKernel 0.99) (ha : AngularContraction) (hC : 1 ≤ C) :
    ∃ A p : ℝ, 1 ≤ A ∧ 1 ≤ p ∧ ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ u : ℝ, 1 ≤ u → A*u^p ≤ n → ∀ i j : ℤ, |(j:ℝ)-i| ≤ C*u*spatialWidth n →
        (clocks n).real {ω | ¬Affordable n i j (A*u^p*beta n) ω} ≤ B/u^m := by
  obtain ⟨D,r,hD,_,hs⟩ := expanded_width ha hC
  obtain ⟨M,q,δ,hM,_,hδ,hk⟩ := hk
  let A := 1+2*D+M
  let p := max (max r q) (max 1 δ⁻¹)
  have hA : 1 ≤ A := by unfold A; linarith
  have hp : 1 ≤ p := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨A,p,hA,hp,?_⟩
  intro m
  refine ⟨M*m.factorial,by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hk,eventually_gt_atTop 0]
    with n hn hn' u hu hu' i j hj
  have hu₀ := zero_lt_one.trans_le hu
  have h₁ : u^r ≤ u^p :=
    rpow_le_rpow_of_exponent_le hu ((le_max_left _ _).trans (le_max_left _ _))
  have h₂ : u^q ≤ u^p :=
    rpow_le_rpow_of_exponent_le hu ((le_max_right _ _).trans (le_max_left _ _))
  have h₃ : u ≤ ((n:ℝ≥0):ℝ)^δ := by
    rw [NNReal.coe_natCast]
    calc
      _ = (u^δ⁻¹)^δ := (rpow_inv_rpow hu₀.le hδ.ne').symm
      _ ≤ _ := rpow_le_rpow (by positivity) (le_trans
        (rpow_le_rpow_of_exponent_le hu (show δ⁻¹ ≤ p from
          (le_max_right _ _).trans (le_max_right _ _)))
        ((le_mul_of_one_le_left (by positivity) hA).trans hu')) hδ.le
  have h₄ : D*u^r ≤ ((n:ℝ≥0):ℝ) := by
    rw [NNReal.coe_natCast]
    exact (mul_le_mul (by unfold A; linarith : D ≤ A) h₁ (by positivity) (by linarith)).trans hu'
  apply (affordable_shift _ _ _ _).trans
  apply le_trans _ ((hn u hu h₃).trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω hh
    apply hω
    obtain ⟨hvel,hcost⟩ := hs n u hu h₄ ((j-i:ℤ):ℝ) (by rwa [Int.cast_sub])
    have ht : (0:ℝ≥0)<n := by exact_mod_cast hn'
    obtain ⟨k,hk',he⟩ := hh 0 (zero_mem_cell (cellSize_pos ht)) (j-i)
      (by rw [Int.cast_zero,sub_zero]; linarith)
    rw [Int.cast_zero,sub_zero] at he
    refine ⟨k,hk',?_⟩
    have hb := beta_pos (n:ℝ≥0)
    unfold A
    linarith only [(abs_le.mp he).2,hcost,mul_le_mul_of_nonneg_left h₁
      (mul_pos hD hb).le,mul_le_mul_of_nonneg_left h₂ (mul_pos hM hb).le,
      show 0 ≤ D*u^p*beta n by positivity,show 0 ≤ u^p*beta n by positivity]
  · rw [exp_neg,← one_div,div_eq_mul_one_div (M*_)]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hM.le
    rw [← div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp u hu₀.le m)

variable {P : Measure Heights} [IsProbabilityMeasure P]

theorem Diffusive.endpoint_tails (hd : Diffusive P)
    (ht : ∀ i, MeasurePreserving (translate i) P P)
    (hw : WidthUpper) (hc : 0 < c) (hc' : c ≤ 1) (hP : PathCostTails c)
    (hk : LocalKernel 0.99) (ha : AngularContraction) (hC : 1 ≤ C) :
    ∃ A p : ℝ, 1 ≤ A ∧ 1 ≤ p ∧ ∀ m : ℕ, 24 ≤ m → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ u : ℝ, 1 ≤ u → A*u^p ≤ n → ∀ i j : ℤ, |(j:ℝ)-i| ≤ C*u*spatialWidth n →
        (P.prod (clocks n)).real {s | ¬EndpointControl n c u (A*u^p*beta n) i j s} ≤
          B/u^m := by
  obtain ⟨A,p,hA,hp,h⟩ := expanded_affordable hk ha hC
  refine ⟨A,p,hA,hp,?_⟩
  intro m hm
  obtain ⟨B,hB,hb⟩ := h m
  obtain ⟨D,hD,hx⟩ := hd.walk_cost_tails ht hw hc hc' hm
  obtain ⟨E,hE,he⟩ := hP m
  refine ⟨D+E+B,by positivity,?_⟩
  filter_upwards [hb,hx,tendsto_natCast_atTop_atTop.eventually he] with n hb hx he u hu hu' i j hj
  have hf : MeasurePreserving (translate i ∘ Prod.fst) (P.prod (clocks n)) P :=
    (ht i).comp measurePreserving_fst
  have hg : MeasurePreserving (reverse ∘ Prod.snd) (P.prod (clocks n)) (clocks n) :=
    (reverse_clocks n).comp measurePreserving_snd
  have hh := (relabel_clocks (Equiv.addRight i) n).comp hg
  let a := A*u^p*beta n
  have hs : {s | ¬EndpointControl n c u a i j s} ⊆
      ((translate i ∘ Prod.fst) ⁻¹' {x | ¬WalkCosts n c u x} ∪
      (relabel (Equiv.addRight i) ∘ reverse ∘ Prod.snd) ⁻¹' {ω | ¬PathCosts n c u ω}) ∪
      (reverse ∘ Prod.snd) ⁻¹' {ω | ¬Affordable n i j a ω} := by
    intro s hs
    by_contra h'
    simp only [Set.mem_union,Set.mem_preimage,Set.mem_ofPred_eq,Function.comp_apply,
      not_or,not_not] at h'
    apply hs
    exact ⟨h'.1.1,GoodSite.translate (a := i) (by rw [sub_self]; exact h'.1.2.1),h'.2⟩
  apply (measureReal_mono hs).trans
  apply (measureReal_union_le _ _).trans
  rw [add_div]
  apply add_le_add
  · apply (measureReal_union_le _ _).trans
    rw [hf.measureReal_preimage (s := {x | ¬WalkCosts n c u x})
      (walkCosts_measurable n c u).compl.nullMeasurableSet,
      hh.measureReal_preimage (s := {ω | ¬PathCosts n c u ω})
      (pathCosts_measurable n c u).compl.nullMeasurableSet,add_div]
    exact add_le_add (hx u hu) (he u hu)
  · rw [hg.measureReal_preimage (s := {ω | ¬Affordable n i j a ω})
      (affordable_measurable n i j a).compl.nullMeasurableSet]
    exact hb u hu hu' i j hj

theorem Diffusive.variation_tails (hd : Diffusive P)
    (ht : ∀ i, MeasurePreserving (translate i) P P)
    (hw : WidthUpper) (hc : 0 < c) (hc' : c ≤ 1) (hP : PathCostTails c)
    (hk : LocalKernel 0.99) (ha : AngularContraction) :
    ∃ A p : ℝ, 1 ≤ A ∧ 1 ≤ p ∧ ∀ m : ℕ, 24 ≤ m → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ:ℝ) ≤ spatialWidth n → ∀ u : ℝ, 1 ≤ u → A*u^p ≤ n →
        (P.prod (clocks n)).real {s | 4*A*u^p*beta n < |gradientTotal ℓ s|} ≤ B/u^m := by
  let C := 4/c+2
  have hC : 1 ≤ C := by unfold C; linarith [show 0 < 4/c by positivity]
  obtain ⟨A,p,hA,hp,h⟩ := hd.endpoint_tails ht hw hc hc' hP hk ha hC
  refine ⟨A,p,hA,hp,?_⟩
  intro m hm
  obtain ⟨B,hB,hb⟩ := h m hm
  refine ⟨B+B,by positivity,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with n hb hn ℓ hℓ hl u hu hu'
  let r := ⌈4/c*u*spatialWidth n⌉₊
  let a := A*u^p*beta n
  have h₁ : 1 ≤ (ℓ:ℝ) := by exact_mod_cast hℓ
  have hu₀ := zero_lt_one.trans_le hu
  have hW := width_pos_nat hn
  have hr : 4/c*u*spatialWidth n ≤ r := Nat.le_ceil _
  have h₂ : (ℓ:ℝ)+r ≤ C*u*spatialWidth n := by
    have hru : (r:ℝ) < 4/c*u*spatialWidth n + 1 := Nat.ceil_lt_add_one (by positivity)
    unfold C
    linarith [le_mul_of_one_le_left hW.le hu]
  have hi : |((ℓ+r:ℤ):ℝ)-↑(0:ℤ)| ≤ C*u*spatialWidth n := by
    simpa [abs_of_nonneg (by positivity : 0 ≤ (ℓ:ℝ)+r)] using h₂
  have hj : |((-r:ℤ):ℝ)-(ℓ:ℤ)| ≤ C*u*spatialWidth n := by
    push_cast
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) r])]
    linarith
  have hs : {s | 4*A*u^p*beta n < |gradientTotal ℓ s|} ≤ᵐ[P.prod (clocks n)]
      {s | ¬EndpointControl n c u a 0 (ℓ+r) s} ∪ {s | ¬EndpointControl n c u a ℓ (-r) s} := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Equilibrium.regular_ae n)] with s hs
    intro he
    by_contra h'
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at h'
    have h₃ := gradientTotal_control hs hn hc hu₀ hr h'.1 h'.2
    have h₄ : 0 ≤ gradientTotal ℓ s := by rw [gradientTotal_eq]; positivity
    apply (not_lt_of_ge _ : ¬4*A*u^p*beta n < |gradientTotal ℓ s|) he
    rw [abs_of_nonneg h₄]
    have h₅ : u ≤ A*u^p := by
      apply le_trans _ (le_mul_of_one_le_left (by positivity) hA)
      simpa using rpow_le_rpow_of_exponent_le hu hp
    apply h₃.trans
    unfold a
    linarith [mul_le_mul_of_nonneg_right h₅ (beta_pos n).le]
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)).trans
  rw [add_div]
  exact (measureReal_union_le _ _).trans (add_le_add (hb u hu hu' _ _ hi) (hb u hu hu' _ _ hj))

end Response

end
end KPZ
