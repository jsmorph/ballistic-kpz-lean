module

public import KPZ.ReferenceShape.FirstCrossing

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}

theorem walk_right (a b : Rate) (r : ℝ) :
    Except (iid (stepLaw a)) (exp (-r)) (fun x => ∀ i : ℤ, 0 ≤ i →
      (b.val-a.val)*(walk i x - i*slope b) < r) := by
  let I (n : ℕ) := Finset.Ioc (0:ℤ) n
  have hm : Monotone I := by
    intro u v h k
    simp only [I,Finset.mem_Ioc]
    omega
  refine (first_crossing a b r hm).imp fun x hx i hi => ?_
  have h := hx i.toNat
  unfold I at h
  rw [Int.toNat_of_nonneg hi,crossing,mem_ofPred_eq,not_le,← Response.walk_sub hi,
    Response.walk_zero,sub_zero,Int.card_Ioc,sub_zero] at h
  rwa [← Int.cast_natCast,Int.toNat_of_nonneg hi] at h

theorem walk_left (a b : Rate) (r : ℝ) :
    Except (iid (stepLaw a)) (exp (-r)) (fun x => ∀ i : ℤ, i ≤ 0 →
      (a.val-b.val)*(walk i x - i*slope b) < r) := by
  let I (n : ℕ) := Finset.Ioc (-(n:ℤ)) 0
  have hm : Monotone I := by
    intro u v h k
    simp only [I,Finset.mem_Ioc]
    omega
  refine (first_crossing a b r hm).imp fun x hx i hi => ?_
  have h := hx (-i).toNat
  unfold I at h
  rw [Int.toNat_of_nonneg (neg_nonneg.mpr hi),neg_neg,crossing,mem_ofPred_eq,not_le,
    ← Response.walk_sub hi,Response.walk_zero,zero_sub,Int.card_Ioc,zero_sub,
    ← Int.cast_natCast,Int.toNat_of_nonneg (neg_nonneg.mpr hi),Int.cast_neg] at h
  linarith only [h]

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}

namespace Tilt

variable (T : Tilt m j)

private theorem divide {A : ℝ} (h : T.step*A < m*T.step^3) : A ≤ T.budget := by
  apply le_of_mul_le_mul_left _ T.pos
  unfold budget
  linarith only [h]

theorem right_upper (h : b.val-a.val = T.step) :
    Except (iid (stepLaw a)) T.error (fun x => ∀ i : ℤ, 0 ≤ i →
      walk i x ≤ i*slope b + T.budget) := by
  refine (walk_right a b _).imp fun x hx i hi => ?_
  have hv := hx i hi
  rw [h] at hv
  linarith only [T.divide hv]

theorem right_lower (h : a.val-b.val = T.step) :
    Except (iid (stepLaw a)) T.error (fun x => ∀ i : ℤ, 0 ≤ i →
      i*slope b - T.budget ≤ walk i x) := by
  refine (walk_right a b _).imp fun x hx i hi => ?_
  have hv := hx i hi
  rw [← neg_sub a.val,h,neg_mul,← mul_neg,neg_sub] at hv
  linarith only [T.divide hv]

theorem left_upper (h : a.val-b.val = T.step) :
    Except (iid (stepLaw a)) T.error (fun x => ∀ i : ℤ, i ≤ 0 →
      walk i x ≤ i*slope b + T.budget) := by
  refine (walk_left a b _).imp fun x hx i hi => ?_
  have hv := hx i hi
  rw [h] at hv
  linarith only [T.divide hv]

theorem left_lower (h : b.val-a.val = T.step) :
    Except (iid (stepLaw a)) T.error (fun x => ∀ i : ℤ, i ≤ 0 →
      i*slope b - T.budget ≤ walk i x) := by
  refine (walk_left a b _).imp fun x hx i hi => ?_
  have hv := hx i hi
  rw [← neg_sub b.val,h,neg_mul,← mul_neg,neg_sub] at hv
  linarith only [T.divide hv]

end Tilt

end
end KPZ.ReferenceShape
