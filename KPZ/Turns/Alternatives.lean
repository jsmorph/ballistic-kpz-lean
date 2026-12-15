module

public import KPZ.Turns.Terminal

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

theorem independent_gain {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hy : Integrable Y μ) (hb : -ε ≤ ∫ x, Y x ∂μ) :
    (∫ x, max (Y x) 0 ∂μ) ≤ (∫ z, max (Y z.1) (Y z.2) ∂μ.prod μ)+ε := by
  have hi : Integrable (fun z : Ω × Ω => max (Y z.1) (Y z.2)) (μ.prod μ) :=
    (hy.comp_fst _).sup (hy.comp_snd _)
  rw [integral_prod _ hi]
  have he : (∫ x, max (Y x) 0 - ε ∂μ) ≤ ∫ x, ∫ y, max (Y x) (Y y) ∂μ ∂μ := by
    apply integral_mono (hy.pos_part.sub (integrable_const _)) hi.integral_prod_left
    intro x
    have hj : Integrable (fun y => max (Y x) (Y y)) μ := (integrable_const _).sup hy
    rw [Pi.sub_apply,← max_sub_sub_right]
    apply max_le
    · have h₁ := integral_mono (integrable_const (Y x)) hj (fun _ => le_max_left _ _)
      rw [integral_const,probReal_univ,one_smul] at h₁
      exact (sub_le_self _ hε).trans h₁
    rw [zero_sub]
    exact hb.trans (integral_mono hy hj (fun _ => le_max_right _ _))
  rw [integral_sub hy.pos_part (integrable_const _),integral_const,probReal_univ,one_smul] at he
  exact sub_le_iff_le_add.mp he

namespace Strip

variable (R : Strip) {n h : ℕ} {a ε K : ℝ}

def Bound (n : ℕ) (a M ε K : ℝ) :=
  YieldBound (historyLaw R.box n) (R.yieldAt n a M) ε K

variable {R}

namespace Bound

variable (H : R.Bound n a M ε K)

include H

theorem pair_integrable : Integrable (R.result n a M) (R.pairLaw n) :=
  (H.finite.comp_fst _).add (H.finite.comp_snd _)

theorem pair_mean : -(2*ε) ≤ ∫ q, R.result n a M q ∂R.pairLaw n := by
  unfold result pairLaw
  rw [integral_add (H.finite.comp_fst _) (H.finite.comp_snd _),integral_fun_fst,
    integral_fun_snd,probReal_univ,one_smul]
  linarith only [H.mean]

theorem pair_square : Integrable (R.squares n a M) (R.pairLaw n) :=
  (H.square.comp_fst _).add (H.square.comp_snd _)

theorem pair_moment : (∫ q, R.squares n a M q ∂R.pairLaw n) ≤ 2*K := by
  unfold squares pairLaw
  let f := fun r => (max (R.yieldAt n a M r) 0)^2
  rw [integral_add (H.square.comp_fst _) (H.square.comp_snd _),integral_fun_fst f,
    integral_fun_snd f,probReal_univ,one_smul]
  exact (add_le_add H.moment H.moment).trans (two_mul _).symm.le


theorem alternative_integrable (h : ℕ) (s : Bool) :
    Integrable (R.alternative n a M s) (experiment n h) :=
  (R.choose_law n h s).integrable_comp_of_integrable H.pair_integrable

theorem alternative_mean (h : ℕ) (s : Bool) :
    -(2*ε) ≤ ∫ ω, R.alternative n a M s ω ∂experiment n h := by
  have he := integral_preserving (R.choose_law n h s)
    (show Measurable (R.result n a M) from .of_discrete)
  exact H.pair_mean.trans he.symm.le

theorem alt_squares (h : ℕ) (s : Bool) :
    Integrable (R.alternativeSquares n a M s) (experiment n h) :=
  (R.choose_law n h s).integrable_comp_of_integrable H.pair_square

theorem alt_moment (h : ℕ) (s : Bool) :
    (∫ ω, R.alternativeSquares n a M s ω ∂experiment n h) ≤ 2*K := by
  have he := integral_preserving (R.choose_law n h s)
    (show Measurable (R.squares n a M) from .of_discrete)
  exact he.le.trans H.pair_moment

theorem comparison (h : ℕ) (hε : 0 < ε) :
    (∫ ω, max (R.alternative n a M false ω) 0 ∂experiment n h) ≤
      (∫ ω, max (R.alternative n a M false ω) (R.alternative n a M true ω) ∂experiment n h)
        + 2*ε := by
  have he := integral_preserving (R.choose_law n h false)
    (show Measurable (fun q => max (R.result n a M q) 0) from .of_discrete)
  have hg := integral_preserving (R.alternatives_law n h)
    (show Measurable (fun x : Pair × Pair => max (R.result n a M x.1) (R.result n a M x.2))
      from .of_discrete)
  apply he.le.trans
  apply (independent_gain (by positivity) H.pair_integrable H.pair_mean).trans
  exact add_le_add_left hg.symm.le _

theorem error_integrable (ha : 0 < a) (h : ℕ) (s : Bool) :
    Integrable (R.error s n h a M) (experiment n h) :=
  (R.gapsTotal_integrable s ha _ _).add
    (((terminalPos_square n h a).add (H.alt_squares h s)).div_const _)

theorem error_mean (ha : 0 < a) (hM : 0 < M) (s : Bool)
    (hb : ∀ x y : ℤ, |y-x| ≤ 2*R.w → (∫ ξ, costGap h a x y ξ ∂clocks h) ≤ ε)
    {C : ℝ} (he : (∫ ξ, positive (total n h) ξ ^ 2 ∂clocks (total n h)) ≤ (C*a)^2)
    (hC : C^2+2*K ≤ ε*M) :
    (∫ ω, R.error s n h a M ω ∂experiment n h) ≤ 4*ε := by
  have hi := terminalPos_square n h a
  have hi' := H.alt_squares h s
  have hj : Integrable (fun ω => (terminalPos n h a ω ^ 2 + R.alternativeSquares n a M s ω)/M)
      (experiment n h) := (hi.add hi').div_const _
  unfold error
  rw [integral_add (R.gapsTotal_integrable s ha _ _) hj,integral_div,integral_add hi hi']
  apply (add_le_add (R.gapsTotal_mean s ha _ _ hb)
    ((div_le_iff₀ hM).mpr ((add_le_add (terminalPos_moment ha he) (H.alt_moment h s)).trans hC))).trans
  exact le_of_eq (by ring)

end Bound
end Strip

end
end KPZ.Turns
