module

public import KPZ.Road.Travel

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

namespace Rule

variable {f : Frame} {Λ : ℕ}

theorem charge_shift (r : Rule f) (Λ : ℕ) (j : ℤ) (n : ℕ) (ω : Inputs) :
    r.chargeAt Λ (j+f.layers) n ω = r.chargeAt Λ j n (shift f.period ω) := by
  unfold chargeAt travel
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_right_comm j (f.layers:ℤ) i,add_right_comm (j+i) (f.layers:ℤ) 1,
    r.periodic,r.periodic]
  exact (stepCost_translate Λ ω.1 f.period _ _ _).symm

theorem charge_flip (r : Rule f) (Λ : ℕ) (j : ℤ) (n : ℕ) (ω : Inputs) :
    r.flip.chargeAt Λ j n ω = r.chargeAt Λ j n (Road.flip ω) := by
  unfold chargeAt travel
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (stepCost_reflect Λ ω.1 _ _ _).symm

theorem mean_flip (r : Rule f) (Λ : ℕ) : r.flip.mean Λ = r.mean Λ := by
  unfold mean
  simp only [charge_flip]
  exact integral_preserving (flip_law Λ) (r.charge_regular _ _ _).1

theorem integral_shift (r : Rule f) (Λ : ℕ) (j : ℤ) (n : ℕ) :
    (∫ ω, r.chargeAt Λ (j+f.layers) n ω ∂inputs Λ) = ∫ ω, r.chargeAt Λ j n ω ∂inputs Λ := by
  simp only [charge_shift]
  exact integral_preserving (shift_law Λ _) (r.charge_regular _ _ _).1

theorem mark_period (r : Rule f) (Λ : ℕ) (j : ℤ) :
    (fun ω => r.mark Λ j (shift f.period ω)) =ᵐ[inputs Λ]
      fun ω => r.mark Λ (j+f.layers) ω - potential Λ f.period ω.1 := by
  have h : ∀ᵐ z ∂world Λ, ∀ a : Point,
      potential Λ a (translate f.period z) =
        potential Λ (a+f.period) z - potential Λ f.period z :=
    ae_all_iff.mpr fun a => potential_translate Λ a _
  filter_upwards [(bits_law Λ).quasiMeasurePreserving.ae h] with ω hw
  rw [mark,mark,r.periodic]
  exact hw _

theorem integral_mark_period (r : Rule f) (hΛ : 0 < Λ) (j : ℤ) :
    (∫ ω, r.mark Λ (j+f.layers) ω ∂inputs Λ) = ∫ ω, r.mark Λ j ω ∂inputs Λ := by
  have h := integral_preserving (shift_law Λ f.period) (r.mark_regular Λ j).1
  have hi : Integrable (fun ω : Inputs => potential Λ f.period ω.1) (inputs Λ) :=
    (bits_law Λ).integrable_comp_of_integrable (integrable_potential _ _)
  rw [integral_congr_ae (r.mark_period Λ j),integral_sub (r.mark_regular _ _).2 hi,
    integral_preserving (bits_law Λ) (measurable_potential _ _),integral_potential hΛ,
    sub_zero] at h
  exact h

theorem charge_add (r : Rule f) (Λ : ℕ) (j : ℤ) (m n : ℕ) (ω : Inputs) :
    r.chargeAt Λ j (m+n) ω = r.chargeAt Λ j m ω + r.chargeAt Λ (j+m) n ω :=
  travel_add _ _ _ _ _ _

theorem integral_charge_add (r : Rule f) (Λ : ℕ) (j : ℤ) (m n : ℕ) :
    (∫ ω, r.chargeAt Λ j (m+n) ω ∂inputs Λ) =
      (∫ ω, r.chargeAt Λ j m ω ∂inputs Λ) + ∫ ω, r.chargeAt Λ (j+m) n ω ∂inputs Λ := by
  simp only [charge_add]
  exact integral_add (r.charge_regular _ _ _).2 (r.charge_regular _ _ _).2

theorem integral_period (r : Rule f) (Λ : ℕ) (j : ℤ) :
    (∫ ω, r.chargeAt Λ j f.layers ω ∂inputs Λ) = r.mean Λ := by
  have h (i : ℤ) (n : ℕ) :
      (∫ ω, r.chargeAt Λ (i+n) f.layers ω ∂inputs Λ) =
        ∫ ω, r.chargeAt Λ i f.layers ω ∂inputs Λ := by
    have he := r.integral_charge_add Λ i n f.layers
    rw [Nat.add_comm,r.integral_charge_add,r.integral_shift] at he
    linarith
  rcases Int.eq_nat_or_neg j with ⟨k,rfl|rfl⟩
  · simpa [mean] using h 0 k
  · simpa [mean] using (h (-(k:ℤ)) k).symm

theorem integral_multiple (r : Rule f) (Λ : ℕ) (j : ℤ) (k : ℕ) :
    (∫ ω, r.chargeAt Λ j (k*f.layers) ω ∂inputs Λ) = k*r.mean Λ := by
  induction k with
  | zero => simp [chargeAt]
  | succ k ih =>
    rw [Nat.succ_mul,r.integral_charge_add,ih,r.integral_period,Nat.cast_succ,add_mul,one_mul]

theorem mean_mul (r : Rule f) (Λ : ℕ) {k : ℕ} (hk : 0 < k) :
    (r.mul hk).mean Λ = k*r.mean Λ :=
  r.integral_multiple _ 0 k

theorem defect_add (r : Rule f) (Λ : ℕ) (j : ℤ) (m n : ℕ) (ω : Inputs) :
    r.defectAt Λ j (m+n) ω = r.defectAt Λ j m ω + r.defectAt Λ (j+m) n ω := by
  simp only [defectAt,charge_add,Nat.cast_add,← add_assoc]
  ring

theorem defect_simultaneous (hΛ : 0 < Λ) :
    ∀ᵐ ω ∂inputs Λ, ∀ (f : Frame) (r : Rule f) (j : ℤ) (n : ℕ),
      0 ≤ r.defectAt Λ j n ω := by
  filter_upwards [(bits_law Λ).quasiMeasurePreserving.ae (potential_steps hΛ)]
    with ω hw f r j n
  rw [defectAt,mark,mark,chargeAt]
  linarith [travel_bound (r.site ω) (r.steps ω) hw j n]

theorem integral_defect_period (r : Rule f) (hΛ : 0 < Λ) (j : ℤ) :
    (∫ ω, r.defectAt Λ j f.layers ω ∂inputs Λ) = r.mean Λ := by
  have hi : Integrable (fun ω => r.chargeAt Λ j f.layers ω - r.mark Λ (j+f.layers) ω)
      (inputs Λ) := (r.charge_regular _ _ _).2.sub (r.mark_regular _ _).2
  unfold defectAt
  rw [integral_add hi (r.mark_regular _ _).2,
    integral_sub (r.charge_regular _ _ _).2 (r.mark_regular _ _).2,
    r.integral_mark_period hΛ,r.integral_period,sub_add_cancel]

theorem integral_defect_multiple (r : Rule f) (hΛ : 0 < Λ) (j : ℤ) (k : ℕ) :
    (∫ ω, r.defectAt Λ j (k*f.layers) ω ∂inputs Λ) = k*r.mean Λ := by
  induction k with
  | zero => simp [defectAt,chargeAt]
  | succ k ih =>
    rw [Nat.succ_mul]
    simp only [defect_add]
    rw [integral_add (r.defect_regular _ _ _).2 (r.defect_regular _ _ _).2,
      ih,r.integral_defect_period hΛ,Nat.cast_succ,add_mul,one_mul]

theorem mean_nonneg (r : Rule f) (hΛ : 0 < Λ) : 0 ≤ r.mean Λ := by
  rw [← r.integral_defect_period hΛ 0]
  exact integral_nonneg_of_ae ((defect_simultaneous hΛ).mono fun _ hw => hw _ _ _ _)

end Rule

end
end KPZ.Road
