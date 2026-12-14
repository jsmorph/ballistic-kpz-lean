module

public import KPZ.Fields.MeanLower

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

variable {t : ℝ≥0} {q : ℝ} {a b c d : ℤ} {ω : Slice}

theorem seed_event_bound {E : Set Slice} (hE : MeasurableSet E) (a : ℤ) (t : ℝ≥0) (A : ℝ) :
    (∫ ω, E.indicator (fun w => (seed a w : ℝ)) ω ∂clocks t) ≤
      (clocks t).real E * A + exp (branching 1*t - A) := by
  have h : (∫ ω, E.indicator (fun w => (seed a w : ℝ)) ω ∂clocks t) ≤
      ∫ ω, E.indicator (fun _ => A) ω + exp (-A) * exp (1 * seed a ω) ∂clocks t := by
    apply integral_mono ((seed_integrable _ _).indicator hE)
      (((integrable_const _).indicator hE).add
        ((seed_exp_integrable t a zero_le_one).const_mul _))
    intro ω
    simp only [Pi.add_apply,one_mul]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω,Set.indicator_of_mem hω,← exp_add]
      linarith [add_one_le_exp (-A + seed a ω)]
    · rw [Set.indicator_of_notMem hω,Set.indicator_of_notMem hω]
      positivity
  rw [integral_add ((integrable_const _).indicator hE)
    ((seed_exp_integrable t a zero_le_one).const_mul _),integral_indicator_const _ hE,
    smul_eq_mul,integral_const_mul] at h
  rw [sub_eq_neg_add,exp_add]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (seed_mgf_bound _ _ zero_le_one) (exp_pos _).le))

theorem Q0_monge (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x)
    (hab : a ≤ b) (hcd : c ≤ d)
    (h : passageScore a d ω ≠ ⊥) (g : passageScore b c ω ≠ ⊥) (t : ℝ≥0) :
    Q0 t a c ω + Q0 t b d ω ≤ Q0 t a d ω + Q0 t b c ω := by
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp h
  obtain ⟨l,hl⟩ := WithBot.ne_bot_iff_exists.mp g
  obtain ⟨u,v,hu,hv,he⟩ := passage_exchange hc hd hab hcd hk.symm hl.symm
  unfold Q0
  rw [score0_eq hu,score0_eq hv,score0_eq hk.symm,score0_eq hl.symm]
  linarith [show (k : ℝ) + l ≤ u + (v : ℝ) by exact_mod_cast he]

private theorem mean_monge_bound (a b c d : ℤ) (hab : a ≤ b) (hcd : c ≤ d)
    (t : ℝ≥0) {E : Set Slice} (hE : MeasurableSet E)
    (h : ∀ ω ∉ E, passageScore a d ω ≠ ⊥ ∧ passageScore b c ω ≠ ⊥) (A : ℝ) :
    B t (c-a) + B t (d-b) ≤ B t (d-a) + B t (c-b) +
      2 * ((clocks t).real E * A + exp (branching 1*t-A)) := by
  let f := fun (x : ℤ) => E.indicator (fun ω => (seed x ω : ℝ))
  have hf (x : ℤ) : Integrable (f x) (clocks t) := (seed_integrable _ _).indicator hE
  have hm : (∫ ω, Q0 t a c ω + Q0 t b d ω ∂clocks t) ≤
      ∫ ω, Q0 t a d ω + Q0 t b c ω + (f a ω + f b ω) ∂clocks t := by
    apply integral_mono_ae ((Q0_integrable _ _ _).add (Q0_integrable _ _ _))
      (((Q0_integrable _ _ _).add (Q0_integrable _ _ _)).add ((hf _).add (hf _)))
    filter_upwards [clocks_consistent t,finite_depth t] with ω hc hd
    simp only [Pi.add_apply,f]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω,Set.indicator_of_mem hω]
      unfold Q0
      linarith only [score0_le_seed (hd a) d,score0_le_seed (hd b) c,
        score0_nonneg a c ω,score0_nonneg b d ω]
    · rw [Set.indicator_of_notMem hω,Set.indicator_of_notMem hω,add_zero,add_zero]
      exact Q0_monge hc hd hab hcd (h ω hω).1 (h ω hω).2 t
  rw [integral_add (Q0_integrable _ _ _) (Q0_integrable _ _ _),
    integral_add (f := fun ω => Q0 t a d ω + Q0 t b c ω) (g := fun ω => f a ω + f b ω)
      ((Q0_integrable _ _ _).add (Q0_integrable _ _ _)) ((hf _).add (hf _)),
    integral_add (Q0_integrable _ _ _) (Q0_integrable _ _ _),integral_add (hf _) (hf _),
    Q0_mean,Q0_mean,Q0_mean,Q0_mean] at hm
  rw [two_mul]
  exact hm.trans (add_le_add le_rfl
    (add_le_add (seed_event_bound hE a t A) (seed_event_bound hE b t A)))

theorem mean_monge (hq : q < 1) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ a b c d : ℤ, a ≤ b → c ≤ d →
      |(d : ℝ) - a| ≤ q*t → |(c : ℝ) - b| ≤ q*t →
      B t (c-a) + B t (d-b) ≤ B t (d-a) + B t (c-b) + exp (-(reachRate q/2)*t) := by
  let r := reachRate q
  have hr : 0 < r := reachRate_pos hq
  filter_upwards [linear_exp_decay (4*(branching 1+r)) 2 hr,eventually_gt_atTop 0]
    with t hd ht a b c d hab hcd had hbc
  let E := {ω | passageScore a d ω = ⊥} ∪ {ω | passageScore b c ω = ⊥}
  have hE : MeasurableSet E := (measurable_unreachable _ _).union (measurable_unreachable _ _)
  have h : ∀ ω ∉ E, passageScore a d ω ≠ ⊥ ∧ passageScore b c ω ≠ ⊥ :=
    fun _ hw => not_or.mp hw
  have hP : (clocks t).real E ≤ exp (-r*t) + exp (-r*t) :=
    (measureReal_union_le _ _).trans (add_le_add
      (inaccessible_le ht hq had) (inaccessible_le ht hq hbc))
  have hA : 0 ≤ (branching 1+r)*t := by unfold branching; positivity
  apply (mean_monge_bound _ _ _ _ hab hcd t hE h ((branching 1+r)*t)).trans
  apply add_le_add le_rfl
  rw [show branching 1*(t : ℝ) - (branching 1+r)*t = -r*t by ring]
  exact le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hP hA) le_rfl) (by norm_num))
      (le_trans (by exact le_of_eq (by ring)) hd)

def correctedMean (q : ℝ) (t : ℝ≥0) (x : ℤ) :=
  B t x + exp (-(reachRate q/2)*t)*(x : ℝ)^2

theorem correctedMean_convex (hq : q < 1) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, |(x : ℝ)| + 1 ≤ q*t →
      2 * correctedMean q t x ≤ correctedMean q t (x-1) + correctedMean q t (x+1) := by
  filter_upwards [mean_monge hq] with t h x hx
  have hplus : |((x+1 : ℤ) : ℝ) - ↑(0 : ℤ)| ≤ q*t := by
    push_cast
    rw [sub_zero]
    exact (abs_add_le _ _).trans (by simpa using hx)
  have hminus : |(x : ℝ) - ↑(1 : ℤ)| ≤ q*t := by
    push_cast
    exact (abs_sub _ _).trans (by simpa using hx)
  have hm := h 0 1 x (x+1) (by omega) (by omega) hplus hminus
  rw [sub_zero,sub_zero,add_sub_cancel_right] at hm
  unfold correctedMean
  push_cast
  linarith only [hm,exp_pos (-(reachRate q/2)*t)]

end
end KPZ.Fields
