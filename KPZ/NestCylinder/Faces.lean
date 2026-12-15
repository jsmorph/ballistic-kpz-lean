module

public import KPZ.NestCylinder.Basic
public import KPZ.Response.CylinderMeeting

@[expose] public section

namespace KPZ

namespace Response

open Intervals

namespace Coordinates

namespace Nest

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Fields Calibration
open Ramp (Prices)
variable {N r : ℝ≥0} {a b A D L ε : ℝ} {J : Prizes} {B E : Box} {u : Option ℝ}

private theorem bounded_score {p : Slice} {x : ℤ} {f : List Move}
    (hp : FiniteDepth p x) (hf : Segment p x f) : (score f:ℝ) ≤ flatLevel x p := by
  obtain ⟨B,hB⟩ := hf.exists
  obtain ⟨k,hk,hk'⟩ := score_above ((Reversal.score_threshold hp).mpr
    ⟨B,f,hB,(rfl : endpoint x f = _),le_rfl⟩)
  exact Nat.cast_le.mpr (hk'.trans ((passageScore_eq.mp hk).le_seed hp))

def baseline (J : Prizes) := J.reward J.nonempty.choose

theorem baseline_le (J : Prizes) (p : Slice) : baseline J ≤ J.free p :=
  (le_add_of_nonneg_left (Nat.cast_nonneg (seed (J.site J.nonempty.choose) p))).trans
    (J.le_free J.nonempty.choose_spec p)

/-- Entrance rewards and free continuations for a fixed exterior. -/
def faces (J : Prizes) (E : Box) (p q : Slice)
    (hp : ∀ i, FiniteDepth p i) (hq : ∀ i, FiniteDepth q i) : Prices where
  pay x z v := z ∈ E ∧ ∃ i ∈ J.indices, ∃ f g,
    Segment p (J.site i) f ∧ endpoint (J.site i) f = x ∧ Segment q z g ∧
      v = J.reward i + score f + score g - baseline J
  bounded := by
    let K := J.free p + ∑ z ∈ E, flatLevel z q - baseline J
    refine ⟨max 0 K,le_max_left _ _,?_⟩
    rintro _ z _ ⟨hz,i,hi,f,g,hf,_,hg,rfl⟩
    have h₁ := (add_le_add (bounded_score (hp _) hf) le_rfl).trans (J.le_free hi p)
    have h₂ := (bounded_score (hq _) hg).trans (Finset.single_le_sum
      (f := fun z => flatLevel z q) (fun _ _ => Nat.cast_nonneg _) hz)
    apply le_trans _ (le_max_right _ _)
    unfold K
    linarith only [h₁,h₂]

private theorem ends_inside {x : ℤ} {f : List Move} {v : History}
    (h : ∀ i ∈ v, i ∈ E) (hf : Path v x f) (hz : endpoint x f ∈ E) : inside E x f := by
  induction hf with
  | nil => exact hz
  | skip _ _ ih => exact ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi)) hz
  | act m _ ih =>
    exact ⟨h _ List.mem_cons_self,ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi)) hz⟩

theorem extend {x : ℤ} {f : List Move} {p : Slice}
    (hc : Consistent p) (hf : Path (p E) x f) (hz : endpoint x f ∈ E) : Segment p x f := by
  apply (ends_inside _ hf hz).segment hc hf
  intro i hi
  rw [← hc E E Finset.Subset.rfl] at hi
  exact of_decide_eq_true (List.mem_filter.mp hi).2

end
end Nest

end Coordinates

end Response

end KPZ
