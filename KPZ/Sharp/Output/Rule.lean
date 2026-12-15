module

public import KPZ.Sharp.Output.Bounds

@[expose] public section

namespace KPZ.Sharp.Output

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower

namespace Route

variable {g : Grid} {c : Setup} {b : ℝ} (r : Route g c b) {ω η : Inputs}
  {i j : ℤ} {v : Vertex} {p : List Vertex} {q : ℝ}

theorem site_local (t j : ℤ) (hj : |t-j| ≤ 1) (hj' : |t-(j+1)| ≤ 1)
    (he : ∀ p, (c.f.mul batch).Support j p → Agree ω η p) :
    r.site (shift (recenter c b) ω) t = r.site (shift (recenter c b) η) t := by
  obtain ⟨_,h,hx⟩ := r.site_present (shift (recenter c b) ω) t
  exact (r.read (η := shift (recenter c b) η) h hx (fun p hp => he _ ⟨r.near_read h hp hj,r.near_read h hp hj'⟩)).symm

theorem slot_batch (c : Setup) : slot c batch = (c.f.mul batch).period := by
  simp only [slot_eq,Frame.mul,Frame.period,Nat.cast_mul]

def rule : Rule (c.f.mul batch) where
  site ω t := r.site (shift (recenter c b) ω) t + (recenter c b).2
  measurable t := ((r.site_measurable t).comp (shift_law c.Λ _).measurable).add measurable_const
  steps ω t := by rw [add_sub_add_right_eq_sub]; exact r.steps _ _
  tracks ω t := r.tracks _ _
  periodic ω t := by
    have he := r.site_add (shift (recenter c b) ω) t batch
    rw [later,slot_batch,shift_shift,add_comm _ (recenter c b),← shift_shift] at he
    exact (congrArg (·+(recenter c b).2) he).trans (add_right_comm _ _ _)
  locality _ _ t he := ⟨congrArg (·+(recenter c b).2) (r.site_local t t (by rw [abs_le]; omega) (by rw [abs_le]; omega) he),
    congrArg (·+(recenter c b).2) (r.site_local (t+1) t (by rw [abs_le]; omega) (by rw [abs_le]; omega) he)⟩

def trip (j : ℤ) (n : ℕ) (ω : Inputs) := travel c.Λ ω.1 (r.site ω) j n

theorem rule_trip (j : ℤ) (n : ℕ) (ω : Inputs) :
    r.rule.chargeAt c.Λ j n ω = r.trip j n (shift (recenter c b) ω) := by
  unfold Rule.chargeAt trip Road.travel
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [show (recenter c b).1 = 0 by rfl,add_zero] using!
    (stepCost_translate c.Λ ω.1 (recenter c b) (j+i)
      (r.site (shift (recenter c b) ω) (j+i)) (r.site (shift (recenter c b) ω) (j+i+1))).symm

theorem trip_regular (j : ℤ) (n : ℕ) : Regular c.Λ (r.trip j n) := by
  have he : r.trip j n = r.rule.chargeAt c.Λ j n ∘ shift (-(recenter c b)) := by
    funext ω
    rw [Function.comp_apply,r.rule_trip,shift_shift,add_neg_cancel,shift_zero]
  rw [he]
  have hh := r.rule.charge_regular c.Λ j n
  have hs := shift_law c.Λ (-(recenter c b))
  exact ⟨hh.1.comp hs.measurable,hs.integrable_comp_of_integrable hh.2⟩

theorem trip_shift (j i : ℤ) (n : ℕ) (ω : Inputs) :
    r.trip (j+(slot c i).1) n ω = r.trip j n (later c i ω) := by
  unfold trip Road.travel
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_right_comm j (slot c i).1 k,add_right_comm (j+k) (slot c i).1 1,
    r.site_add,r.site_add]
  exact (stepCost_translate c.Λ ω.1 (slot c i) _ _ _).symm

theorem trip_multiple (j : ℤ) (n : ℕ) :
    (∫ ω, r.trip j (n*c.f.layers) ω ∂inputs c.Λ) =
      n * ∫ ω, r.trip j c.f.layers ω ∂inputs c.Λ := by
  induction n with
  | zero => simp [trip]
  | succ n ih =>
    have he (ω : Inputs) : r.trip j ((n+1)*c.f.layers) ω =
        r.trip j (n*c.f.layers) ω + r.trip j c.f.layers (later c n ω) := by
      rw [Nat.succ_mul,← r.trip_shift]
      simp only [trip,slot_eq,travel_add,Nat.cast_mul]
    simp only [he]
    have hi := (r.trip_regular j c.f.layers)
    have hi' : Integrable (fun ω => r.trip j c.f.layers (later c n ω)) (inputs c.Λ) :=
      (later_law c n).integrable_comp_of_integrable hi.int
    rw [integral_add (r.trip_regular _ _).int hi',ih,
      later_mean c n hi.meas,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem rule_mean (j : ℤ) :
    r.rule.mean c.Λ = batch * ∫ ω, r.trip j c.f.layers ω ∂inputs c.Λ := by
  rw [← r.rule.integral_period _ j]
  simp only [r.rule_trip]
  rw [integral_preserving (shift_law c.Λ _) (r.trip_regular j _).meas]
  exact r.trip_multiple _ _

end Route

end
end KPZ.Sharp.Output
