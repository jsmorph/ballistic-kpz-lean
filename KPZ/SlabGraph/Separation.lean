module

public import KPZ.SlabGraph.Moments
public import KPZ.Centered.Median

@[expose] public section

namespace KPZ.SlabGraph

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields BoxBounds Comparison.Endpoint
noncomputable section

variable {n s : ℕ} {a b A u v C D K q δ ε : ℝ} {x y : ℤ}

open MarkedRows Resample
variable {X : Type*} {Y : (Fin n → X) → Table n} {F : (Fin n → X) → ℝ}

open Response
variable [MeasurableSpace X] {μ : Fin n → Measure X} [∀ i, IsProbabilityMeasure (μ i)]

def Controlled (μ : Fin n → Measure X) (Y : (Fin n → X) → Table n) (q K : ℝ) : Prop :=
  ∀ u : ℝ, 1 ≤ u → Except (Measure.pi μ) (3*exp (-u)/n) (fun ω => Bounds q u K (Y ω))

variable (h : Prices q ε C Y F) (hC : 1 ≤ C) (hK : 1 ≤ K) (hq : 8 ≤ q) (hn : 1 ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hf : Measurable F) (hc : Controlled μ Y q K)

include h hC hK hq hn he he' hf hc in
private theorem separate (hu : 1 ≤ u) (a : ℝ) :
    (Measure.pi μ).real {ω | F ω ≤ a} *
      (Measure.pi μ).real {ω | a + 4*radius n q ε C K u ≤ F ω} ≤
    (Measure.pi μ).real (Centered.window F a (radius n q ε C K u)) / 8 +
      4 * (3*exp (-u)) := by
  let G := fun w : Draw (Fin n) X => Bounds q u K (Y (pick ∅ w)) ∧
    Bounds q u K (Y (pick Finset.univ w))
  let B := {w | ¬G w}
  let E := toMeasurable (pairs μ) B
  have hm : MeasurableSet E := measurableSet_toMeasurable _ _
  have hB : (pairs μ).real E ≤ 3*exp (-u)/n + 3*exp (-u)/n := by
    rw [measureReal_def,measure_toMeasurable]
    exact ((hc u hu).pull (pick_law μ ∅)).and ((hc u hu).pull (pick_law μ Finset.univ))
  have hb : Centered.DrawBudget F (fun _ => E) (radius n q ε C K u) := by
    intro w
    by_cases hw : G w
    · obtain ⟨d,hd,hd'⟩ := h.changes hC hK hu hq he' w hw.1 hw.2
      exact ⟨d,hd,fun i _ => hd' i⟩
    exact ⟨fun _ => 0,by simpa using sq_nonneg (radius n q ε C K u),
      fun _ hi => (hi (subset_toMeasurable _ _ hw)).elim⟩
  have hs : 0 < size n q u := size_pos n q (zero_lt_one.trans_le hu)
  have hr : 0 < radius n q ε C K u := by unfold radius; positivity
  apply (hb.separate μ (fun _ => hm) hr hf a).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB
    (Nat.cast_nonneg _)) zero_le_two).trans_eq
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  ring

include h hC hn hc in
theorem Prices.crude (hu : 1 ≤ u) :
    (Measure.pi μ).real {ω | C*K*((n:ℝ)+u^4) < |F ω|} ≤ 3*exp (-u) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply le_trans _ ((hc u hu).mono (div_le_self (by positivity) hn'))
  apply measureReal_mono _ (measure_ne_top _ _)
  exact fun _ ho hb => not_lt_of_ge (h.absolute (zero_le_one.trans hC) hb) ho

include h hC hK hn hf hc in
theorem Prices.integrable : Integrable F (Measure.pi μ) := by
  have ht : ∀ u : ℝ, 1 ≤ u → (Measure.pi μ).real
      {ω | (C*K*(n+1:ℝ))*u^(4:ℝ) < |F ω|} ≤ 3*exp (-u) := by
    intro u hu
    apply le_trans _ (h.crude hC hn hc hu)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    apply lt_of_le_of_lt _ hω
    rw [mul_assoc (C*K),add_mul,one_mul]
    norm_num
    exact mul_le_mul_of_nonneg_left (add_le_add
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hu)) le_rfl) (by positivity)
  exact (norm_tail (by norm_num) (by norm_num) (by positivity) hf ht
    le_rfl ENNReal.one_ne_top).finite.integrable le_rfl

private theorem median_le {ν : Measure (Fin n → X)} [IsProbabilityMeasure ν] {m b r : ℝ}
    (hm : 1/2 ≤ ν.real {ω | F ω ≤ m+r}) (hm' : 1/2 ≤ ν.real {ω | m-r ≤ F ω})
    (hb : ν.real {ω | b < |F ω|} < 1/2) : |m| ≤ b+r := by
  rw [abs_le]
  constructor
  · by_contra! hh
    apply hb.not_ge (hm.trans (measureReal_mono _ (measure_ne_top _ _)))
    intro ω hw
    change F ω ≤ m+r at hw
    exact lt_of_lt_of_le (by linarith : b < -F ω) (neg_le_abs _)
  · by_contra! hh
    apply hb.not_ge (hm'.trans (measureReal_mono _ (measure_ne_top _ _)))
    intro ω hw
    change m-r ≤ F ω at hw
    exact lt_of_lt_of_le (by linarith : b < F ω) (le_abs_self _)

include h hC hK hq hn he he' hf hc in
theorem Prices.median :
    ∃ m : ℝ, |m| ≤ 1400*C*K*n ∧ ∀ u : ℝ, 1 ≤ u →
      (Measure.pi μ).real {ω |
        80*ε*C*K*u^(q-1)*√(size n q u) < |F ω - m|} ≤ 98*exp (-u) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let r₀ := 5*ε*C*K*√n
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  obtain ⟨m,hm,hm'⟩ := Centered.median_interval hf (h.integrable hC hK hn hf hc) hr₀
  refine ⟨m,?_,fun u hu => ?_⟩
  · have hh : 3*exp (-6) < 1/2 := by
      rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
      linarith [add_one_le_exp 6]
    have hs : √(n:ℝ) ≤ (n:ℝ) := by
      rw [sqrt_eq_rpow]
      exact rpow_le_self_of_one_le hn' (by norm_num)
    apply (median_le hm hm' ((h.crude hC hn hc (by norm_num : (1:ℝ) ≤ 6)).trans_lt hh)).trans
    have hc₀ : 0 ≤ C*K := by positivity
    have hs' : r₀ ≤ 5*C*K*n := by
      unfold r₀
      apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
      gcongr
      nlinarith
    linarith only [hs',mul_le_mul_of_nonneg_left hn' hc₀,mul_nonneg hc₀ (Nat.cast_nonneg n)]
  · have ht := size_pos n q (zero_lt_one.trans_le hu)
    have hs : r₀ ≤ radius n q ε C K u := by
      have hr : (n:ℝ) ≤ size n q u := le_add_of_nonneg_right (by positivity)
      unfold r₀ radius
      exact mul_le_mul (le_mul_of_one_le_right (by positivity)
        (one_le_rpow hu (by linarith))) (sqrt_le_sqrt hr) (by positivity) (by positivity)
    have h₁ : 1/2 ≤ (Measure.pi μ).real {ω | F ω ≤ m+radius n q ε C K u} :=
      hm.trans (measureReal_mono (fun _ hw => le_trans hw (add_le_add le_rfl hs)))
    have h₂ : 1/2 ≤ (Measure.pi μ).real {ω | m-radius n q ε C K u ≤ F ω} :=
      hm'.trans (measureReal_mono (fun _ hw => le_trans (sub_le_sub_left hs _) hw))
    have h₃ := Centered.median_tail μ (hr₀.trans_le hs) (by positivity) h₁ h₂
      (separate h hC hK hq hn he he' hf hc hu) ⌈2*u⌉₊
    apply le_trans _ (h₃.trans ?_)
    · apply measureReal_mono _ (measure_ne_top _ _)
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      apply lt_of_le_of_lt _ hω
      have hk : 5*(⌈2*u⌉₊:ℝ)+1 ≤ 16*u := by
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*u)]
      apply (mul_le_mul_of_nonneg_right hk (hr₀.trans_le hs).le).trans_eq
      rw [radius,show q-1 = 1+(q-2) by ring,rpow_add (by positivity),rpow_one]
      ring
    have hh := exp_le_exp.mpr
      (show -(⌈2*u⌉₊:ℝ)/2 ≤ -u by linarith [Nat.le_ceil (2*u)])
    linarith

end

end KPZ.SlabGraph
