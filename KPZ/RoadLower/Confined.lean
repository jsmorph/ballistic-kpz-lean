module

public import KPZ.RoadLower.Join
public import KPZ.Road.Lift
public import KPZ.RoadUpper.Error

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Penalty Road Barrier

variable {h l : ℤ} {Z : Environment} {X : ℤ → ℤ} {B : Block n}

variable {θ C : ℝ} {d e l₀ : ℤ}
open scoped Classical

open ProbabilityTheory
variable {ω η : Inputs}

variable {S U : Finset Point} {A B' : Set Inputs}

variable {Y : ℤ → ℤ}


variable {K L M : ℝ}

theorem wall_bound (n R : ℕ) (a b : ℝ) (y : ℤ) :
    (clocks n).real (offer n 0 y a) ≤
      (historyLaw (KPZ.window 0 R) n).real {r | KPZ.Short.reaches 0 y (speed*n-a) r} +
      ((grid 1 n).real (RoadUpper.flight n Set.univ {y} (-b)) +
       ((grid 1 n).real (RoadUpper.flight n {0} {-(R:ℤ)} (a+b+speed)) +
        (grid 1 n).real (RoadUpper.flight n {0} {(R:ℤ)} (a+b+speed)))) := by
  have hm : MeasurePreserving (slab 0 n) (grid 1 n) (clocks n) := by
    simpa using (slab_law (Nat.zero_le n) le_rfl)
  rw [← hm.measureReal_preimage (offer_measurable _ _ _ _).nullMeasurableSet,
    ← ((clocks_in n (KPZ.window 0 R)).comp hm).measureReal_preimage
      MeasurableSet.of_discrete.nullMeasurableSet]
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))))
  apply real_mono_ae
  filter_upwards [coherent_ae 1 n] with ω hc h
  by_cases hU : ω ∈ RoadUpper.flight n Set.univ {y} (-b)
  · exact Or.inr (Or.inl hU)
  by_cases hl : ω ∈ RoadUpper.flight n {0} {-(R:ℤ)} (a+b+speed)
  · exact Or.inr (Or.inr (Or.inl hl))
  by_cases hr : ω ∈ RoadUpper.flight n {0} {(R:ℤ)} (a+b+speed)
  · exact Or.inr (Or.inr (Or.inr hr))
  obtain ⟨k,hk,hq⟩ := RoadUpper.restricted_leg hc h hU hl hr
  exact Or.inl ⟨k,hk,by linarith only [hq]⟩

theorem wall (A : Setup α) (hp : 0 < p) (hK : 0 < K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ i : ℕ in atTop, ∀ R : ℕ, L*Dyad.radius α i ≤ R →
      ∀ y : ℤ, ∀ a : ℝ, a ≤ K*amplitude α i →
      p ≤ (clocks (Dyad.duration i)).real (offer (Dyad.duration i) 0 y a) →
      p/2 ≤ (historyLaw (KPZ.window 0 R) (Dyad.duration i)).real
        {r | KPZ.Short.reaches 0 y (speed*↑(Dyad.duration i)-a) r} := by
  obtain ⟨S,hS,hs⟩ := A.high_savings Nat.one_pos (by positivity : 0 < p/6)
  obtain ⟨L,hL,hl⟩ := RoadUpper.long_flight A (by positivity : 0 < p/6)
    (by positivity : 0 < K+S+1)
  refine ⟨max 1 L,le_max_left _ _,?_⟩
  filter_upwards [hs,hl,(amplitude_large A.alpha).eventually_ge_atTop speed] with
    i hs hl hi R hR z a ha ho
  let n := Dyad.duration i
  let b := S*amplitude α i
  have hW := Dyad.radius_pos α i
  have h₁ : (grid 1 n).real (RoadUpper.flight n Set.univ {z} (-b)) ≤ p/6 :=
    hs n (by simp [n]) _ _ (Or.inr (short_singleton hW.le _))
  have ht : a+b+speed ≤ (K+S+1)*amplitude α i := by
    unfold b
    linarith only [ha,hi]
  have he (y : ℤ) (hy : |(y:ℝ)|=(R:ℝ)) :
      (grid 1 n).real (RoadUpper.flight n {0} {y} (a+b+speed)) ≤ p/6 :=
    (measureReal_mono (link_mono Set.Subset.rfl Set.Subset.rfl ht) (measure_ne_top _ _)).trans
      (hl n le_rfl y (by rw [hy]; exact (mul_le_mul_of_nonneg_right
        (le_max_right _ _) hW.le).trans hR))
  linarith only [wall_bound n R a b z,ho,h₁,he (-(R:ℤ)) (by simp),he R (by simp)]


theorem bridge_path (hΛ : 0 < Λ) (hv : 0 ≤ Penalty.v Λ)
    (he : |speed-Penalty.v Λ| * n ≤ 1) (hy : y.natAbs ≤ n) (hr : y.natAbs ≤ R)
    (ha : a+1 ≤ (Λ:ℝ)/2) (hh : hits (KPZ.window 0 R) 0 (n*Λ^10) ω < (Λ:ℝ)/2)
    (hb : speed*n-a ≤ bridgeGain Λ (Penalty.window ω.1 0 (n*Λ^10)) R y) :
    ∃ X : ℤ → ℤ, Paid (KPZ.window 0 R) ω.1 X 0 (n*Λ^10) ∧ X 0 = 0 ∧ X (↑(n*Λ^10:ℕ)) = y ∧
      travel Λ ω.1 X 0 (n*Λ^10) ≤ a+1 := by
  let m := n*Λ^10
  have hy' : y.natAbs ≤ m := hy.trans (Nat.le_mul_of_pos_right n (by positivity))
  obtain ⟨u,⟨hu,hc⟩,h⟩ := bridge_attained Λ (Penalty.window ω.1 0 m) hy' hr
  let X (i : ℤ) := loc u (min i.toNat m)
  have hX (i : ℕ) (hi : i ≤ m) : X (0+i) = 0+loc u i := by simp [X,min_eq_left hi]
  have ht : travel Λ ω.1 X 0 m ≤ a+1 := by
    rw [travel_word Λ _ X 0 0 u hX,h]
    have hτ : (tau Λ:ℝ)*(m:ℝ)=n := by
      unfold m
      rw [Nat.cast_mul,Nat.cast_pow,mul_comm (n:ℝ),← mul_assoc,tau_mul hΛ,one_mul]
    rw [mul_assoc,hτ]
    linarith only [hb,he,mul_le_mul_of_nonneg_right (neg_le_abs (speed-Penalty.v Λ))
      (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨X,?_,by simp [X],by change X m = y; simp [X,loc_last,hu],ht⟩
  have h₁ (i) (_ : (0:ℤ) ≤ i) (_ : i < 0+(m:ℤ)) : X i ∈ KPZ.window 0 R := by
    simpa [X,mem_window] using hc (min i.toNat m) (min_le_right _ _)
  have h₂ (i : ℤ) : |X (i+1)-X i| ≤ 1 := by
    have hi : min (i+1).toNat m = min i.toNat m ∨
        (min (i+1).toNat m = min i.toNat m + 1 ∧ min i.toNat m < m) := by omega
    rcases hi with hi|⟨hi,hi'⟩
    · simp [X,hi]
    simpa [X,hi] using loc_step_abs u hi'
  by_contra hp
  linarith only [hh,ha,ht,unpaid hv h₁ h₂ hp]

def Excess (Λ n : ℕ) (D : Box) (θ M : ℝ) (S U : Set ℤ) :=
  {ω : Inputs | factor M ≤ weight Λ θ S U (view D 0 n ω)}

theorem excess_prob {S U : Set ℤ} (h : expectedWeight Λ n D θ S U ≤ factor C) (M : ℝ) :
    (inputs Λ).real (Excess Λ n D θ M S U) ≤ exp (C-M) := by
  let f := weight Λ θ S U (D := D) (n := n)
  have hm : Measurable (fun ω => f (view D 0 n ω)) :=
    (Measurable.of_discrete (f := f)).comp (measurable_view _ _ _)
  have he : factor M ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos M)).ne'
  have h₁ := meas_ge_le_lintegral_div (μ := inputs Λ) hm.aemeasurable he ENNReal.ofReal_ne_top
  rw [view_law] at h₁
  have h₂ : inputs Λ (Excess Λ n D θ M S U) ≤ factor (C-M) := by
    apply h₁.trans
    exact (ENNReal.div_le_iff he ENNReal.ofReal_ne_top).mpr
      (by rw [← factor_add,sub_add_cancel]; exact h)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂).trans_eq
    (ENNReal.toReal_ofReal (exp_pos _).le)

end
end KPZ.RoadLower
