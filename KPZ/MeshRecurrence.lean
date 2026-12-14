module

public import KPZ.MeshMoment

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Real Filter Topology
open scoped NNReal
noncomputable section

variable {n i Λ : ℕ} {p z ε K : ℝ}

def ordinaryFactor (Λ : ℕ) (p z ε : ℝ) :=
  exp ((exp (z*dual p + ε)-1) * (tau Λ:ℝ))

def penaltyFactor (Λ : ℕ) (p z : ℝ) := 2 * exp (z * (|p| - Λ))

def mass (ε : ℝ) := ∑' a, decayWeight (ε * (1+speed)⁻¹) a

theorem mass_pos (he : 0 < ε) : 0 < mass ε := by
  have := speed_pos
  exact (decayWeight_summable (by positivity : 0 < ε * (1+speed)⁻¹)).tsum_pos
    (fun _ => by unfold decayWeight; positivity) (0,0) (by unfold decayWeight; positivity)

theorem initial_moment (Λ : ℕ) (p : ℝ) (hz : 0 ≤ z) (he : 0 < ε) (n : ℕ) (a : ℤ × ℕ) :
    (∫ η, pointWeight p z a η ∂clocks (n*tau Λ)) ≤
      decayWeight (ε * (1+speed)⁻¹) a * ordinaryFactor Λ p z ε ^ n := by
  apply le_trans (pointWeight_estimate p hz he _ a)
  rw [ordinaryFactor,← exp_nat_mul,NNReal.coe_mul,NNReal.coe_natCast,mul_left_comm]

theorem jump_moment (Λ : ℕ) (p z : ℝ) (a : ℤ × ℕ) (hi : i < n) :
    Integrable (jumpWeight Λ p z i a) (grid (tau Λ) n) ∧
    (∫ ω, jumpWeight Λ p z i a ω ∂grid (tau Λ) n) =
      (∫ η, pointWeight p z a η ∂clocks (i*tau Λ)) *
      partition Λ p z (n-(i+1)) * penaltyFactor Λ p z := by
  obtain ⟨hL,eL⟩ := jumpTerm_law Λ p z a (a.1-1) hi
  obtain ⟨hR,eR⟩ := jumpTerm_law Λ p z a (a.1+1) hi
  refine ⟨(hL.add hR).const_mul _,?_⟩
  unfold jumpWeight penaltyFactor
  rw [integral_const_mul,integral_add hL hR,eL,eR]
  ring

theorem record_moment (Λ : ℕ) (p : ℝ) (hz : 0 ≤ z) (he : 0 < ε)
    (a : ℤ × ℕ) (ih : ∀ m < n, partition Λ p z m ≤
      K * (ordinaryFactor Λ p z ε + K * penaltyFactor Λ p z)^m) :
    Integrable (recordWeight Λ p z a) (grid (tau Λ) n) ∧
    (∫ ω, recordWeight Λ p z a ω ∂grid (tau Λ) n) ≤
      decayWeight (ε * (1+speed)⁻¹) a *
        (ordinaryFactor Λ p z ε + K * penaltyFactor Λ p z)^n := by
  let μ := grid (tau Λ) n
  let D := decayWeight (ε * (1+speed)⁻¹) a
  let A := ordinaryFactor Λ p z ε
  let B := penaltyFactor Λ p z
  let Q := A + K * B
  have ha : 0 < A := exp_pos _
  have hb : 0 < B := by unfold B penaltyFactor; positivity
  have hd : 0 < D := by unfold D decayWeight; positivity
  have hfi : Integrable (pointWeight p z a) (clocks (n*tau Λ)) :=
    (integrable_const _).indicator (point a.1 a.2).measurable_arrived
  have hf : Measurable (pointWeight p z a) :=
    measurable_const.indicator (point a.1 a.2).measurable_arrived
  have h₀ : Integrable (fun ω => pointWeight p z a (collapse ω)) μ :=
    (collapse_grid _ _).integrable_comp_of_integrable hfi
  have hi (i) (h : i ∈ Finset.range n) : Integrable (jumpWeight Λ p z i a) μ :=
    (jump_moment Λ p z a (Finset.mem_range.mp h)).1
  refine ⟨h₀.add (integrable_finsetSum _ hi),?_⟩
  unfold recordWeight
  rw [integral_add h₀ (integrable_finsetSum _ hi),integral_finsetSum _ hi,
    integral_preserving (collapse_grid _ _) hf]
  have hs : (∑ i ∈ Finset.range n, ∫ ω, jumpWeight Λ p z i a ω ∂μ) ≤
      D * (∑ i ∈ Finset.range n, A ^ i * Q ^ (n-1-i)) * (K*B) := by
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i h
    have hi' := Finset.mem_range.mp h
    rw [(jump_moment Λ p z a hi').2]
    have hpos : 0 ≤ partition Λ p z (n-(i+1)) := integral_nonneg (fun _ => (exp_pos _).le)
    have hh := mul_le_mul (initial_moment Λ p hz he i a)
      (ih (n-(i+1)) (by omega)) hpos (mul_nonneg hd.le (pow_nonneg ha.le _))
    apply le_trans (mul_le_mul_of_nonneg_right hh hb.le)
    rw [show n-(i+1) = n-1-i by omega]
    unfold Q B A D
    exact le_of_eq (by ring)
  refine le_trans (add_le_add (initial_moment Λ p hz he n a) hs) ?_
  change D*A^n + D * (∑ i ∈ Finset.range n, A^i * Q^(n-1-i)) * (K*B) ≤ D*Q^n
  rw [mul_assoc D (∑ _ ∈ _, _),show K*B = -(A-Q) by unfold Q; ring,
    mul_neg,geom_sum₂_mul]
  exact le_of_eq (by ring)


theorem partition_bound (Λ : ℕ) (p : ℝ) (hz : 0 ≤ z) (he : 0 < ε) (n : ℕ) :
    partition Λ p z n ≤ mass ε *
      (ordinaryFactor Λ p z ε + mass ε * penaltyFactor Λ p z)^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let Q := ordinaryFactor Λ p z ε + mass ε * penaltyFactor Λ p z
    have h := bits_law Λ n
    have hi : Integrable (fun ω => tiltExp Λ p z 0 (layers ω)) (grid (tau Λ) n) :=
      h.integrable_comp_of_integrable (tiltExp_integrable Λ p z 0 n)
    have hs := decayWeight_summable (by have := speed_pos; positivity : 0 < ε * (1+speed)⁻¹)
    unfold partition
    rw [← integral_preserving h (measurable_tiltExp Λ p z 0)]
    change (∫ ω, tiltExp Λ p z 0 (layers ω) ∂grid (tau Λ) n) ≤
      (∑' a, decayWeight (ε * (1+speed)⁻¹) a) * Q^n
    rw [← tsum_mul_right]
    apply integral_le_series (g := recordWeight Λ p z) hi (fun _ => (exp_pos _).le)
      (fun a => (record_moment Λ p hz he a ih).1) (recordWeight_nonneg Λ p z)
      (hs.mul_right _) (fun a => (record_moment Λ p hz he a ih).2)
    exact (grid_consistent (tau Λ) n).mono fun _ hω => record_upper Λ p hz hω

end
end KPZ.Penalty
