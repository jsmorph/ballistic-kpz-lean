module

public import KPZ.ReferenceSpatial.First

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
open Response (walk)
variable {β : Rate}
open Comparison.Endpoint

def threshold (A D u : ℝ) := (A+4*u+818)*D^2

def success (A D u : ℝ) (p : Index m) : Set State :=
  {w | w.2 ∈ first (A*D) (threshold A D u) p ∧
    (4*u+10)*D ≤ backValue (2*m) w (-m)}

theorem success_measurable (A D u : ℝ) (p : Index m) :
    MeasurableSet (success A D u p) :=
  ((measurable_first _ _ p).preimage measurable_snd).inter
    (measurableSet_le measurable_const (measurable_back _ _))

theorem successful (A D u : ℝ) (p : Index m) (w : State) (z : Environment)
    (hw : (A+4*u+810-800)*D ≤ backValue (2*m-time p) w (column p))
    (hz : z ∈ first (A*D) (threshold A D u) p) :
    combine (time p) (w,z) ∈ success A D u p := by
  refine ⟨first_splice hz _,?_⟩
  have he := splice_bound w z (column_ge p) hz.1.1 (2*m-time p)
  rw [Nat.add_sub_of_le (time_le p)] at he
  linarith only [he,hw,hz.1.2.2]

theorem first_cost (hD : 2 ≤ D) (hm : (2*m+1:ℝ) ≤ D^3) (A u : ℝ) (p : Index m)
    (h : Towards β D (offset (2*m-time p) (column p))) :
    (1/2)*field.real (first (A*D) (threshold A D u) p) ≤
      (process β).real (success A D u p) := by
  let E := first (A*D) (threshold A D u) p
  rcases E.eq_empty_or_nonempty with he|⟨z,hz⟩
  · change (1/2)*field.real E ≤ _
    rw [he,measureReal_empty,mul_zero]
    exact measureReal_nonneg
  have hn : ((2*m-time p:ℕ):ℝ) ≤ D^3 :=
    le_trans (by exact_mod_cast Nat.sub_le (2*m) (time p) :
      ((2*m-time p:ℕ):ℝ) ≤ (2*m:ℕ)) (by push_cast;linarith)
  have hi : (A+4*u+810+8)*D^2 ≤ |(offset (2*m-time p) (column p):ℝ)| := by
    rw [show A+4*u+810+8 = A+4*u+818 by ring]
    exact hz.1.2.1
  have hh := h.back_good hD hn hi
  refine (mul_le_mul_of_nonneg_right hh measureReal_nonneg).trans ?_
  rw [← measureReal_prod_prod,← (combine_law β (time p)).measureReal_preimage
    (success_measurable _ _ _ _).nullMeasurableSet]
  exact measureReal_mono (fun _ hw => successful A D u p _ _ hw.1 hw.2) (measure_ne_top _ _)

theorem success_sum (hD : 2 ≤ D) (hm : (2*m+1:ℝ) ≤ D^3)
    (hb : |2*β.val-1| ≤ 1/(2*D)) (A u : ℝ) :
    (∑ p : Index m, (process β).real (success A D u p)) ≤ 2*exp (-u) := by
  have hd : Pairwise (fun p q : Index m =>
      Disjoint (success A D u p) (success A D u q)) := by
    intro p q h
    exact disjoint_left.mpr fun _ hp hq => disjoint_left.mp
      (disjoint_first m (A*D) (threshold A D u) h) hp.1 hq.1
  rw [← measureReal_iUnion_fintype hd (fun _ => success_measurable _ _ _ _)]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (back_upper hD hm hb u)
  intro w hw
  obtain ⟨i,hi⟩ := mem_iUnion.mp hw
  exact hi.2

theorem high_bound (hD : 2 ≤ D) (hm : (2*m+1:ℝ) ≤ D^3) (A u : ℝ) :
    field.real (High m (A*D) (threshold A D u)) ≤ 8*exp (-u) := by
  obtain ⟨β₁,β₂,h₁,h₂⟩ := rates hD
  have h₃ : Towards β₁ D 0 := Or.inl ⟨le_rfl,h₁⟩
  have h₄ : Towards β₂ D 0 := Or.inr ⟨le_rfl,h₂⟩
  have hi (p : Index m) : (1/2)*field.real (first (A*D) (threshold A D u) p) ≤
      (process β₁).real (success A D u p)+(process β₂).real (success A D u p) := by
    rcases le_total 0 (offset (2*m-time p) (column p)) with h|h
    · exact le_add_of_le_of_nonneg (first_cost hD hm A u p (Or.inl ⟨h,h₁⟩)) measureReal_nonneg
    exact le_add_of_nonneg_of_le measureReal_nonneg (first_cost hD hm A u p (Or.inr ⟨h,h₂⟩))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hi p)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hs
  rw [High,measureReal_iUnion_fintype (disjoint_first _ _ _) (fun _ => measurable_first _ _ _)]
  linarith only [hs,success_sum hD hm (h₃.bound hD) A u,success_sum hD hm (h₄.bound hD) A u]

end
end KPZ.ReferenceSpatial
