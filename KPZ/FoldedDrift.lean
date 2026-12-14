module

public import KPZ.SingleRing
public import KPZ.Speed

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter Topology
open scoped NNReal ENNReal Fin.CommRing
noncomputable section

namespace Folded.Drift

variable {W D Q L : ℕ} [NeZero W] (p : Drift W D Q L)

def increment (d : State W) (i : Fin W) : ℝ :=
  (Q : ℝ) * gain d i + p.V (update D d i) - p.V d

theorem sum_increment {d : State W} (hd : p.valid d) :
    (L : ℝ) ≤ ∑ i, p.increment d i := by
  unfold increment
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,le_sub_iff_add_le]
  exact_mod_cast p.drift d hd

def reward (d : State W) (X : Fin W → ℤ) (ω : Slice) : ℝ :=
  p.cap + (Q : ℝ) * payoff D d X ω

theorem reward_integrable (d : State W) (X : Fin W → ℤ) (t : ℝ≥0) :
    Integrable (p.reward d X) (clocks t) :=
  (integrable_const _).add ((payoff_integrable D d X t).const_mul _)

def Lower (t : ℝ≥0) (K : ℝ) : Prop :=
  ∀ d X, p.valid d → Representatives X →
    K + p.V d ≤ ∫ ω, p.reward d X ω ∂clocks t

theorem initial_lower : p.Lower 0 0 := by
  intro d X hd _
  rw [zero_add]
  have h : (p.V d : ℝ) ≤ p.cap := by exact_mod_cast p.bounded d hd
  apply h.trans
  simpa only [integral_const,probReal_univ,one_smul] using
    (integral_mono (integrable_const (p.cap : ℝ)) (p.reward_integrable d X 0)
      (fun ω => le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ Q * (payoff D d X ω : ℝ))))

theorem lower_single {t : ℝ≥0} {K : ℝ} (ht : p.Lower t K) (d : State W) (X : Fin W → ℤ)
    (hd : p.valid d) (hX : Representatives X) (ω : Slice) (hω : Consistent ω)
    (hj : ∀ᵐ η ∂clocks t, ∀ x, FiniteDepth (join (ω,η)) x)
    (hi : Integrable (fun η => p.reward d X (join (ω,η))) (clocks t)) :
    K + p.V d + changeValue X (p.increment d) ω ≤
      ∫ η, p.reward d X (join (ω,η)) ∂clocks t := by
  by_cases h : ∃ i, ω ∈ wins X i
  · obtain ⟨i,he⟩ := h
    let d' := update D d i
    let X' := nextSite d X i
    have hh := ht d' X' (p.closed d hd i) (hX.next d i)
    rw [change_eq hX _ he]
    calc
      _ = (Q : ℝ) * gain d i + (K + p.V d') := by unfold increment d'; ring
      _ ≤ (Q : ℝ) * gain d i + ∫ η, p.reward d' X' η ∂clocks t := by gcongr
      _ = ∫ η, (Q : ℝ) * gain d i + p.reward d' X' η ∂clocks t := by
        rw [integral_add (integrable_const _) (p.reward_integrable d' X' t),
          integral_const,probReal_univ,one_smul]
      _ ≤ _ := by
        apply integral_mono_ae ((integrable_const _).add (p.reward_integrable d' X' t)) hi
        filter_upwards [clocks_consistent t,finite_depth t,hj] with η hη heη hjoin
        have hle : (gain d i : ℝ) + payoff D d' X' η ≤ payoff D d X (join (ω,η)) := by
          exact_mod_cast payoff_step (D := D) (d := d) (X := X) (i := i) (B := sites X)
            hω hη heη hjoin he
        change (Q : ℝ) * gain d i + p.reward d' X' η ≤ p.reward d X _
        unfold reward
        linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg Q)]
  rw [change_zero _ h,add_zero]
  apply (ht d X hd hX).trans
  apply integral_mono_ae (p.reward_integrable d X t) hi
  filter_upwards [hj] with η hjoin
  unfold reward
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (payoff_suffix hjoin)) (Nat.cast_nonneg _))

theorem lower_add {t : ℝ≥0} {K : ℝ} (ht : p.Lower t K) (s : ℝ≥0) :
    p.Lower (s+t) (K + singleMass W s * L) := by
  intro d X hd hX
  have hi : Integrable (fun v => p.reward d X (join v)) ((clocks s).prod (clocks t)) :=
    (join_clocks s t).integrable_comp_of_integrable (p.reward_integrable d X (s+t))
  have hj := (join_clocks s t).quasiMeasurePreserving.ae (finite_depth (s+t))
  have hg : 0 ≤ singleMass W s := by unfold singleMass; positivity
  calc
    _ ≤ K + p.V d + singleMass W s * ∑ i, p.increment d i := by
      linarith [mul_le_mul_of_nonneg_left (p.sum_increment hd) hg]
    _ = ∫ ω, K + p.V d + changeValue X (p.increment d) ω ∂clocks s := by
      rw [integral_add (integrable_const _) (change_integrable _ _ _),integral_const,
        probReal_univ,one_smul,change_integral hX]
    _ ≤ ∫ ω, ∫ η, p.reward d X (join (ω,η)) ∂clocks t ∂clocks s := by
      apply integral_mono_ae ((integrable_const _).add (change_integrable _ _ _)) hi.integral_prod_left
      filter_upwards [clocks_consistent s,Measure.ae_ae_of_ae_prod hj,hi.prod_right_ae]
        with ω hω hjoin hi'
      exact p.lower_single ht d X hd hX ω hω hjoin hi'
    _ = _ := by
      rw [← integral_prod _ hi]
      exact integral_preserving (join_clocks s t) (f := p.reward d X) (by unfold reward; fun_prop)

theorem lower_multiple (s : ℝ≥0) (n : ℕ) :
    p.Lower (n*s) ((n : ℝ) * (singleMass W s * L)) := by
  induction n with
  | zero => simpa using p.initial_lower
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,add_comm ((n : ℝ≥0) * s)]
    exact p.lower_add ih s

theorem bound_multiple (s : ℝ≥0) (n : ℕ) :
    (n : ℝ) * (singleMass W s * L) ≤ p.cap + (Q : ℝ) * (speed * (n*s)) := by
  let X : Fin W → ℤ := fun i => i.val
  have hx : Representatives X := by
    intro i
    rw [show X i = (i.val : ℤ) from rfl,Int.cast_natCast,Fin.cast_val_eq_self]
  have h := p.lower_multiple s n _ _ p.start hx
  simp only [reward,X,payoff_initial] at h
  rw [integral_add (integrable_const _) ((seed_integrable _ _).const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul] at h
  have hm := mul_le_mul_of_nonneg_left (mean_le_speed (n*s)) (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
  rw [NNReal.coe_mul,NNReal.coe_natCast] at hm
  unfold mean at hm
  linarith [Nat.cast_nonneg (α := ℝ) (p.V (initial W D))]

include p in
theorem limit_multiple {s : ℝ≥0} (hs : 0 < s) :
    exp (-(W : ℝ) * s) * L ≤ (Q : ℝ) * speed := by
  by_contra! h
  have hd := mul_pos (sub_pos.mpr h) (NNReal.coe_pos.mpr hs)
  obtain ⟨n,hn⟩ := exists_nat_gt ((p.cap : ℝ) /
    ((exp (-(W : ℝ) * s) * L - Q * speed) * s))
  have hu := p.bound_multiple s n
  unfold singleMass at hu
  linarith [(div_lt_iff₀ hd).mp hn]

include p in
theorem speed_bound : (L : ℝ) ≤ (Q : ℝ) * speed := by
  have hc : Continuous (fun s : ℝ≥0 => exp (-(W : ℝ) * s) * L) := by fun_prop
  have h : exp (-(W : ℝ) * (0 : ℝ≥0)) * L ≤ (Q : ℝ) * speed :=
    le_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (eventually_mem_nhdsWithin.mono fun _ hs => p.limit_multiple hs)
  simpa using h

end Folded.Drift
end
end KPZ
