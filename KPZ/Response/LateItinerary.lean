module

public import KPZ.Response.LateDates

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

variable {n : ℕ} {x : ℤ} {r : Sequence (n+2)} {w : Itinerary (n+2)}

theorem ofFn_tail {α : Type} (f : Fin (n+2) → List α) :
    List.ofFn (Fin.tail f) = List.ofFn (center f) ++ [f (Fin.last (n+1))] := by
  rw [List.ofFn_succ',List.concat_eq_append]
  simp only [Fin.tail,Fin.succ_last]
  rfl

theorem joined_center {α : Type} (f : Fin (n+2) → List α) :
    joined f = f 0 ++ joined (center f) ++ f (Fin.last (n+1)) := by
  rw [joined_succ,joined,ofFn_tail,List.flatten_append,List.flatten_singleton,List.append_assoc]
  rfl

theorem site_center (x : ℤ) (w : Itinerary (n+2)) (i : Fin n) :
    site x w i.castSucc.succ = site (endpoint x (w 0)) (center w) i := by
  rw [site_succ,site,ofFn_tail,List.take_append_of_le_length (by simp)]
  rfl

theorem site_last (x : ℤ) (w : Itinerary (n+2)) :
    site x w (Fin.last (n+1)) = endpoint (endpoint x (w 0)) (joined (center w)) := by
  rw [← Fin.succ_last,site_succ,site,ofFn_tail,Fin.val_last,
    List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)]
  rfl

theorem center_follows (h : Follows x w r) :
    Follows (endpoint x (w 0)) (center w) (center r) := by
  intro i
  exact (site_center x w i) ▸ h i.castSucc.succ

theorem identify {p u q : List Move} (h : Follows x w r) (he : joined w = p++u++q)
    (hp : Path (r 0) x p) (hu : Path (joined (center r)) (endpoint x p) u) :
    w 0 = p ∧ joined (center w) = u ∧ w (Fin.last (n+1)) = q := by
  rw [joined_center,List.append_assoc,List.append_assoc p] at he
  obtain ⟨h₁,h₂⟩ := matching_prefix (h 0) hp he
  change w 0 = p at h₁
  rw [← h₁] at hu
  exact ⟨h₁,matching_prefix (center_follows h).path hu h₂⟩

theorem core_sum (w : Itinerary (n+2)) (z L : ℝ) :
    (∑ i ∈ core n, z*((score (w i):ℝ)-L)) =
      z*((score (joined (center w)):ℝ)-n*L) := by
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,core_card,nsmul_eq_mul,
    Ramp.cuts_score,core,Finset.sum_map,Meeting.panels,Finset.sum_map]
  rfl

end Late

end Response

end
end KPZ
