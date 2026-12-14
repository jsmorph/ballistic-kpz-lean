module

public import KPZ.Intervals.Kernel
public import KPZ.Intervals.Centering

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Equilibrium

variable {π : ProbabilityMeasure Profile} {a b c : ℝ} {x y : ℤ}

/-- The deposition kernel with inaccessible pairs assigned the value ⊥. -/
def K (a b : ℝ) (x y : ℤ) (z : Trajectory) : WithBot ℕ :=
  passageScore y x (reverse (noise z (a,b)))

def Maximizes (a b : ℝ) (x y : ℤ) (z : Trajectory) : Prop :=
  ∃ k : ℕ, K a b x y z = ↑k ∧ H b y z = H a x z + k - speed*(b-a)

theorem K_backwards (a b : ℝ) (x y : ℤ) (z : Trajectory) :
    K a b x y z = passageScore y x (backwards (noise z) (-b,-a)) := by
  simp [K,backwards]

theorem K_measurable (a b : ℝ) (x y : ℤ) (k : ℕ) :
    MeasurableSet {z | K a b x y z = ↑k} :=
  (passageScore_measurable y x k).preimage
    (measurable_reverse.comp ((measurable_pi_apply _).comp measurable_noise))

theorem Maximizes.measurable (a b : ℝ) (x y : ℤ) :
    MeasurableSet {z | Maximizes a b x y z} := by
  simp only [Maximizes,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k => (K_measurable a b x y k).inter
    (measurableSet_eq_fun (measurable_H b y)
      (((measurable_H a x).add measurable_const).sub measurable_const))

theorem H_variational (hπ : StationarySlopes π) (hab : a ≤ b) :
    ∀ᵐ z ∂joint hπ, ∀ y,
      IsGreatest {v : ℝ | ∃ x k, K a b x y z = ↑(k : ℕ) ∧ v = H a x z + k - speed*(b-a)}
        (H b y z) := by
  filter_upwards [H_step hπ hab,noise_regular hπ a b] with z hz hω
  intro y
  constructor
  · obtain ⟨x,k,hk,he⟩ := flow_attained hω (pin (state a z)) y
    refine ⟨x,k,hk,?_⟩
    have hs := hz x y
    rw [he,Int.cast_add,Int.cast_natCast] at hs
    linarith
  · rintro v ⟨x,k,hk,rfl⟩
    have h : (pin (state a z) x : ℝ) + k ≤ (flow (pin (state a z)) (noise z (a,b)) y : ℝ) := by
      exact_mod_cast offer_le_flow hω (pin (state a z)) hk
    linarith [hz x y]

theorem H_offer (hπ : StationarySlopes π) (hab : a ≤ b) :
    ∀ᵐ z ∂joint hπ, ∀ x y k, K a b x y z = ↑(k : ℕ) →
      H a x z + k - speed*(b-a) ≤ H b y z := by
  filter_upwards [H_variational hπ hab] with z h
  exact fun x y k he => (h y).2 ⟨x,k,he,rfl⟩

theorem maximizing_exists (hπ : StationarySlopes π) (hab : a ≤ b) :
    ∀ᵐ z ∂joint hπ, ∀ y, ∃ x, Maximizes a b x y z := by
  filter_upwards [H_variational hπ hab] with z h
  exact fun y => (h y).1

theorem candidate_interval (hπ : StationarySlopes π) (a b : ℝ) :
    ∀ᵐ z ∂joint hπ, ∀ y, ∃ n, ∀ x, K a b x y z ≠ ⊥ → x ∈ window y n := by
  filter_upwards [noise_regular hπ a b] with z h
  intro y
  obtain ⟨n,hn⟩ := score_support (h.2 y)
  refine ⟨n,?_⟩
  intro x hx
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp hx
  exact mem_window.mpr ((Nat.le_add_right _ _).trans (hn x k hk.symm))

theorem maximizing_finite (hπ : StationarySlopes π) (a b : ℝ) :
    ∀ᵐ z ∂joint hπ, ∀ y, {x | Maximizes a b x y z}.Finite := by
  filter_upwards [candidate_interval hπ a b] with z hz
  intro y
  obtain ⟨n,hn⟩ := hz y
  apply (window y n).finite_toSet.subset
  rintro x ⟨k,hk,_⟩
  exact hn x (by rw [hk]; exact WithBot.coe_ne_bot)

theorem maximizing_support (hπ : StationarySlopes π) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ z ∂joint hπ, {x | Maximizes (-t) 0 x 0 z}.Nonempty ∧
      {x | Maximizes (-t) 0 x 0 z}.Finite := by
  filter_upwards [maximizing_exists hπ (neg_nonpos.mpr ht),maximizing_finite hπ (-t) 0]
    with z hn hf
  exact ⟨hn _,hf _⟩


theorem candidate_tail (hπ : StationarySlopes π) (a b : ℝ) (y : ℤ) (m : ℕ) :
    joint hπ {z | ∃ x, m ≤ (x-y).natAbs ∧ K a b x y z ≠ ⊥} ≤
      min 1 (ENNReal.ofReal (Real.exp (3 * Real.exp 1 * duration a b - m))) := by
  have hp := (reverse_clocks _).comp (noise_clocks hπ a b)
  apply le_trans _ ((hp.measure_preimage_le _).trans (word_bound _ y m))
  apply measure_mono
  rintro z ⟨x,hx,he⟩
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp he
  unfold K at hk
  obtain ⟨B,w,p,e,_⟩ := score_has_path hk.symm
  refine ⟨B,w,p,?_⟩
  rw [← e] at hx
  exact hx.trans ((Nat.le_add_right _ _).trans (decision_bound y w))

theorem maximizing_tail (hπ : StationarySlopes π) (a b : ℝ) (y : ℤ) (m : ℕ) :
    joint hπ {z | ∃ x, m ≤ (x-y).natAbs ∧ Maximizes a b x y z} ≤
      min 1 (ENNReal.ofReal (Real.exp (3 * Real.exp 1 * duration a b - m))) := by
  apply le_trans _ (candidate_tail hπ a b y m)
  apply measure_mono
  rintro z ⟨x,hx,k,hk,_⟩
  exact ⟨x,hx,by rw [hk]; exact WithBot.coe_ne_bot⟩

end
end KPZ.Intervals
