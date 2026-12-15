module

public import KPZ.TiltLaw.Shift

@[expose] public section

namespace KPZ.TiltLaw

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Drift Equilibrium KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T V : ℝ≥0} {w : Pair}
  {n m j : ℕ}

open Finset

def radius (n i : ℕ) : ℝ := ((i:ℝ)+1)*n

def ramp (n : ℕ) (p : ℝ) : Line :=
  ∑ i ∈ range n, Drift.segment (-radius n i) (radius n i) (p/n)

private theorem finite_shift (h : Brownian.Law σ V) (hV : 0 < V)
    (hn : 0 < n) (p : ℝ) (s : Finset ℕ) :
    ∃ F, Shift σ (∑ i ∈ s, Drift.segment (-radius n i) (radius n i) (p/n)) F ∧
      ∀ f g : Line, F f - F g = p/n/V * ∑ i ∈ s,
        (Drift.gap (-radius n i) (radius n i) f - Drift.gap (-radius n i) (radius n i) g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simpa using Shift.zero σ,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨F,hF,hsub⟩ := ih
    have hr : 0 < radius n i := by unfold radius; positivity
    have hs := Shift.interval h hV (neg_lt_self hr) (p/n)
    rw [sum_insert hi,add_comm]
    refine ⟨_,hF.add hs,fun f g => ?_⟩
    rw [add_sub_add_comm,hsub,sum_insert hi]
    have he (f g d : Line) (i : ℕ) :
        Drift.gap (-radius n i) (radius n i) (f-d) - Drift.gap (-radius n i) (radius n i) (g-d) =
          Drift.gap (-radius n i) (radius n i) f - Drift.gap (-radius n i) (radius n i) g := by
      simp only [Drift.gap,ContinuousMap.sub_apply]
      ring
    simp_rw [he]
    ring

def jump (τ : Time) (n : ℕ) (p : ℝ) (j : ℕ) (w : Pair) : ℝ :=
  gain τ (ramp n p) (radius n j) w - gain τ (ramp n p) (-radius n j) w

theorem ramp_shift (h : Brownian.Law σ V) (hV : 0 < V)
    (hn : 0 < n) (p : ℝ) :
    ∃ F, Shift σ (ramp n p) F ∧ ∀ (τ : Time) (w : Pair),
      ratio τ (ramp n p) F w = p/n/V * ∑ j ∈ range n, jump τ n p j w := by
  obtain ⟨F,hF,hsub⟩ := finite_shift h hV hn p (range n)
  refine ⟨F,hF,fun τ w => ?_⟩
  rw [ratio,hsub]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [Drift.gap,update_eval,ContinuousMap.add_apply,jump,gain]
  ring

theorem radius_ge (n i : ℕ) : (n:ℝ) ≤ radius n i := by
  unfold radius
  nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) i]

theorem ramp_apply (n : ℕ) (p x : ℝ) :
    ramp n p x = ∑ i ∈ range n, Drift.segment (-radius n i) (radius n i) (p/n) x := by
  simp [ramp,ContinuousMap.sum_apply]

theorem ramp_inside (hn : 0 < n) (hx : |x| ≤ n) (p : ℝ) : ramp n p x = p*x := by
  rw [ramp_apply]
  trans ∑ _i ∈ range n, p/n*x
  · refine sum_congr rfl fun i _ => ?_
    have h := hx.trans (radius_ge n i)
    exact segment_inside (by linarith [abs_nonneg x]) (by linarith [abs_nonneg x])
      (abs_le.mp h).1 (abs_le.mp h).2 _
  rw [sum_const,card_range,nsmul_eq_mul]
  field_simp

theorem slope (hn : 0 < n) (p : ℝ) : n*|p/(n:ℝ)| = |p| := by
  rw [abs_div,abs_of_pos (Nat.cast_pos.mpr hn : 0 < (n:ℝ))]
  field_simp

theorem ramp_lip (hn : 0 < n) (hp : |p| ≤ A) : LipschitzWith A (ramp n p) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,ramp_apply,ramp_apply,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _i ∈ range n, |p/(n:ℝ)| * |x-y|)
  · refine sum_le_sum fun i _ => ?_
    have he := (segment_lipschitz (-radius n i) (radius n i) (A := |p/(n:ℝ)|.toNNReal)
      (Real.le_coe_toNNReal _)).dist_le_mul x y
    simpa only [Real.dist_eq,Real.coe_toNNReal _ (abs_nonneg _)] using he
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,slope hn]
  exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

end
end KPZ.TiltLaw
