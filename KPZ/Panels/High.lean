module

public import KPZ.Panels.Control

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction KPZ.Lattice

variable {J P T : ℕ} {A δ : ℝ} {c : Setup} {x : Point} {ω : Inputs}

theorem bill_bound (c : Setup) (P : ℕ) (x : Point) (ω : Inputs) :
    bill c P x ω ≤ c.saving P (radius P) x ω + 5*c.localBudget P (radius P) x ω := by
  have ht := c.neighborhood_le (P := P) (T := radius P) (ω := ω) (x := x) (z := x)
    (by simp [distance])
  have hx : ((P:ℝ)+1) * c.light P x ω ≤ c.localBudget P (radius P) x ω := by
    apply mul_le_mul _ ht (c.light_nonneg _ _ _) (by have := joinBound_pos P; positivity)
    unfold joinBound
    linarith [Nat.cast_nonneg (α := ℝ) P]
  unfold bill
  linarith only [hx]

theorem high_bill (hA : 0 ≤ A) (c : Setup) (P : ℕ) (x : Point) (ω : Inputs) :
    high (6*A) (bill c P x ω) ≤
      6*(high A (c.saving P (radius P) x ω) + high A (c.localBudget P (radius P) x ω)) := by
  have h := bill_bound c P x ω
  have hu := high_nonneg hA (c.saving P (radius P) x ω)
  have hv := high_nonneg hA (c.localBudget P (radius P) x ω)
  rw [high]
  split
  next hh =>
    rcases le_total (c.localBudget P (radius P) x ω) (c.saving P (radius P) x ω) with he|he
    · have ht : A < c.saving P (radius P) x ω := by linarith only [h,hh,he]
      rw [high,ite_eq_left ht]
      linarith only [h,he,hv]
    · have ht : A < c.localBudget P (radius P) x ω := by linarith only [h,hh,he]
      rw [show high A (c.localBudget P (radius P) x ω) = c.localBudget P (radius P) x ω by
        simp [high,ht]]
      linarith only [h,he,hu]
  exact mul_nonneg (by norm_num) (add_nonneg hu hv)

theorem high_bill_sum (hA : 0 ≤ A) (c : Setup) (P : ℕ) (S : Finset Point) (ω : Inputs) :
    ∑ x ∈ S, high (6*A) (bill c P x ω) ≤
      6*((∑ x ∈ S, high A (c.saving P (radius P) x ω)) +
        ∑ x ∈ S, high A (c.localBudget P (radius P) x ω)) := by
  apply (Finset.sum_le_sum fun x _ => high_bill hA c P x ω).trans_eq
  rw [← Finset.mul_sum,Finset.sum_add_distrib]

theorem light_budget_tail (P T : ℕ) (hδ : 0 < δ) :
    ∀ᶠ A : ℝ in atTop, ∀ c : Setup, OnEvents (inputs c.Λ) (fun L ω =>
      ∀ S, Tour 0 L S → ∑ x ∈ S, high A (c.localBudget P T x ω) ≤ δ*(L+1)) := by
  let R := 2*(T+Junction.radius P)
  let M := budgetBound P T
  have ht : Tendsto (fun A : ℝ => 48*((R:ℝ)+1)^2 * (2*Real.sqrt M) / A^15)
      atTop (𝓝 0) :=
    (tendsto_pow_atTop (by decide : (15:ℕ) ≠ 0)).const_div_atTop _
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds (half_pos hδ))] with A hA h₁
  intro c
  let Z := c.localBudget P T
  let Y := fun x => high A ∘ Z x
  have hY (x) : Measurable (Y x) := (high_measurable A).comp (c.localBudget_measurable _ _ x)
  have hZ : RangeBound (inputs c.Λ) Y R := (c.localBudget_range P T).high A
  obtain ⟨B,hB⟩ := c.localBudget_bounded P T
  have hb (x ω) : Y x ω ∈ Set.Icc 0 (max 0 B) := by
    refine ⟨high_nonneg hA.le _,?_⟩
    unfold Y Function.comp Z high
    split
    · exact (hB x ω).trans (le_max_right _ _)
    · exact le_max_left _ _
  obtain ⟨hi,hu⟩ := power_tail (μ := inputs c.Λ) (Z := Y)
    (k := 15) (budgetBound_pos P T).le hA (by decide)
    (high_tail hA (Z := Z) fun x _ h => c.localBudget_tail P T x h)
  have he : 48*((R:ℝ)+1)^2*
      (∫ u in Set.Ioi (0:ℝ), Real.sqrt (uniformTail (inputs c.Λ) Y u)) + δ/2 ≤ δ := by
    apply le_trans (b := 48*((R:ℝ)+1)^2*(2*Real.sqrt M/A^15) + δ/2)
    · gcongr
    rw [← mul_div_assoc]
    linarith only [h₁]
  apply OnEvents.of_ae
  · intro L
    apply measurableSet_setOfPred.mpr
    refine Measurable.forall fun S => Measurable.forall fun _ => ?_
    exact measurableSet_setOfPred.mp (measurableSet_le
      (Finset.measurable_fun_sum S fun x _ => hY x) measurable_const)
  filter_upwards [hZ.eventual_sparse hY hb hi (half_pos hδ) 0 1] with ω hω
  filter_upwards [hω] with L hL
  intro S hS
  have hx := tour_best hS (f := fun x => high A (Z x ω)) (fun _ => high_nonneg hA.le _)
  apply (hx.trans hL).trans
  rw [Nat.cast_one,mul_one]
  exact mul_le_mul_of_nonneg_right he (by positivity)

def highSavings (c : Setup) (P : ℕ) (A : ℝ) (ω : Inputs) (S : Finset Point) :=
  ∑ x ∈ S, high A (c.saving P (radius P) x ω)

theorem trace_sum (c : Setup) (P : ℕ) (A : ℝ) (ω : Inputs) (X : ℤ → ℤ) (N d : ℕ) :
    highSavings c P A ω (cells c X N d) =
      ((trace c X N d).map (fun x => high A (c.saving P (radius P) x ω))).sum := by
  have hn : (trace c X N d).Nodup :=
    (Lower.as_list (tourLength_spec (cells c X N d))).choose_spec.2.1
  rw [← List.sum_toFinset _ hn,trace_eq,highSavings]

def FieldBound (c : Setup) (J P : ℕ) (κ A f ε : ℝ) (L₀ : ℕ) (ω : Inputs) :=
  ∀ L ≥ L₀, ∀ X N, steps X → Tour 0 L (cells c X N (4*J)) →
    Budget c P ω X N κ f (ε*(L+1) + 18*highSavings c P A ω (cells c X N (4*J)))

theorem field_bound {U : Ultrafilter ℕ} {C : ℕ → Setup} {κ K ε : ℝ}
    (hs : Spacing J P) (hK : Hull.Supports (U:Filter ℕ) C P κ K)
    (hκ : 0 ≤ κ) (hε : 0 < ε) :
    ∀ᶠ A : ℝ in atTop, ∃ f : ℝ, 0 ≤ f ∧ ∀ᶠ m in (U:Filter ℕ),
      OnEvents (inputs (C m).Λ) (FieldBound (C m) J P κ A f ε) := by
  have hd : 0 < ε/19 := by positivity
  filter_upwards [eventually_gt_atTop 0,light_budget_tail P (radius P) hd] with A ha hb
  obtain ⟨f,hf,hp⟩ := projection hs hK hκ (A := 6*A) (by positivity) hd
  refine ⟨f,hf,?_⟩
  filter_upwards [hp] with m hm
  apply (hm.and (hb (C m)).tail).mono
  intro l ω hw L hl X N hx ht
  have he := Projects.applies hs hκ hf hw.1 L hl X N hx ht
  apply he.mono
  unfold highSavings
  linarith only [hw.2 L hl _ ht,high_bill_sum ha.le (C m) P (cells (C m) X N (4*J)) ω]

end
end KPZ.Panels
