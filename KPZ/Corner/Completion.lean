module

public import KPZ.Corner.Completion.Finish
public import KPZ.Corner.Last
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section

variable {Ω : Type*}

private def endsAt (T : Cell → Ω → ℝ) (D : Shape) (t : ℝ) (x : Cell) : Set Ω :=
  {ω | finish T (D.erase x) ω < T x ω ∧ T x ω ≤ t}

private theorem pairwise_endsAt (T : Cell → Ω → ℝ) (D : Shape) (t : ℝ) :
    (↑(corners D) : Set Cell).PairwiseDisjoint (endsAt T D t) := by
  intro x hx y hy hxy
  apply Set.disjoint_left.mpr
  intro ω h k
  have h₁ := le_finish T ω (Finset.mem_erase.mpr ⟨hxy,(mem_corners.mp hx).1⟩)
  have h₂ := le_finish T ω (Finset.mem_erase.mpr ⟨hxy.symm,(mem_corners.mp hy).1⟩)
  exact (h₁.trans_lt k.1).not_ge (h₂.trans h.1.le)

variable [MeasurableSpace Ω] {P : Measure Ω}
  {T : Cell → Ω → ℝ} {D : Shape} {x : Cell} {t : ℝ}

private theorem finish_event (hd : D.Nonempty)
    (hp : ∀ᵐ ω ∂P, (∀ x ∈ D, 0 < T x ω) ∧
      ∀ x ∈ D, ∀ y ∈ D, x < y → T x ω < T y ω)
    (hne : ∀ x ∈ corners D, ∀ᵐ ω ∂P, finish T (D.erase x) ω ≠ T x ω) (t : ℝ) :
    {ω | finish T D ω ≤ t} =ᵐ[P] ⋃ x ∈ corners D, endsAt T D t x := by
  filter_upwards [hp,(eventually_all_finset _).mpr hne] with ω hω hu
  simp only [mem_ofPred_eq,mem_iUnion,endsAt]
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := D.exists_max_image (fun y => T y ω) hd
    have hc : x ∈ corners D := by
      refine mem_corners.mpr ⟨hx,fun y hy hxy => ?_⟩
      exact (hxy.eq_or_lt.resolve_right fun e => (he y hy).not_gt (hω.2 x hx y hy e)).symm
    have hm : finish T (D.erase x) ω ≤ T x ω :=
      finish_le.mpr ⟨(hω.1 x hx).le,fun y hy => he y (Finset.mem_of_mem_erase hy)⟩
    exact ⟨x,hc,hm.lt_of_ne (hu x hc),(le_finish T ω hx).trans h⟩
  · rintro ⟨x,hx,he,ht⟩
    rw [finish_erase T ω (mem_corners.mp hx).1,max_eq_right he.le]
    exact ht

variable [IsProbabilityMeasure P]

private theorem last_cell (hm : ∀ x, Measurable (T x)) (hx : x ∈ D)
    {R W : Ω → ℝ} (hR : Measurable R) (hW : HasLaw W (expMeasure 1) P)
    (hi : IndepFun W (fun ω => (R ω,finish T (D.erase x) ω)) P)
    (ha : ∀ᵐ ω ∂P, 0 ≤ R ω ∧ R ω ≤ finish T (D.erase x) ω ∧ T x ω = R ω + W ω)
    (ht : 0 ≤ t) :
    (∀ᵐ ω ∂P, finish T (D.erase x) ω ≠ T x ω) ∧
    P.real (endsAt T D t x) =
      ∫ u in (0:ℝ)..t, completion P T (D.erase x) u - completion P T D u := by
  have hS := measurable_finish hm (D.erase x)
  constructor
  · filter_upwards [last_no_ties hR hS hW hi,ha] with ω hω h
    rwa [h.2.2]
  refine Eq.trans (b := P.real {ω | finish T (D.erase x) ω < R ω + W ω ∧ R ω + W ω ≤ t})
    (measureReal_congr ?_) ?_
  · filter_upwards [ha] with ω h
    simp only [endsAt,mem_ofPred_eq,h.2.2]
  rw [last_integral hR hS hW hi (ha.mono fun _ h => ⟨h.1,h.2.1⟩) ht]
  apply intervalIntegral.integral_congr
  intro u _
  refine congrArg (P.real {ω | finish T (D.erase x) ω ≤ u} - ·) (measureReal_congr ?_)
  filter_upwards [ha] with ω h
  simp only [finish_erase T ω hx,h.2.2,max_le_iff]

private theorem rate_intervalIntegrable (D : Shape) (a b : ℝ) :
    IntervalIntegrable (rate (completion P T) D) volume a b := by
  let f := fun x : Cell => fun u => completion P T (D.erase x) u - completion P T D u
  have he : rate (completion P T) D = ∑ x ∈ corners D, f x := by
    funext u
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact IntervalIntegrable.sum _ fun _ _ =>
    (completion_mono _).intervalIntegrable.sub (completion_mono _).intervalIntegrable

theorem completion_solves {u : ℕ → ℤ} {N : ℕ} (hm : ∀ x, Measurable (T x))
    (hp : ∀ D, Fits u N D → ∀ᵐ ω ∂P, (∀ x ∈ D, 0 < T x ω) ∧
      ∀ x ∈ D, ∀ y ∈ D, x < y → T x ω < T y ω)
    (hl : ∀ D, Fits u N D → ∀ x ∈ corners D, ∃ R W : Ω → ℝ, Measurable R ∧
      HasLaw W (expMeasure 1) P ∧ IndepFun W (fun ω => (R ω,finish T (D.erase x) ω)) P ∧
      ∀ᵐ ω ∂P, 0 ≤ R ω ∧ R ω ≤ finish T (D.erase x) ω ∧ T x ω = R ω + W ω) :
    Solves u N (completion P T) := by
  have he (D : Shape) (hD : Fits u N D) (t : ℝ) (ht : 0 ≤ t) :
      completion P T D t = (if D = ∅ then 1 else 0) +
        ∫ s in (0:ℝ)..t, rate (completion P T) D s := by
    rcases D.eq_empty_or_nonempty with h|h
    · subst D
      simp [completion_empty ht,rate,corners]
    have hc (x : Cell) (hx : x ∈ corners D) :
        (∀ᵐ ω ∂P, finish T (D.erase x) ω ≠ T x ω) ∧
        P.real (endsAt T D t x) =
          ∫ s in (0:ℝ)..t, completion P T (D.erase x) s - completion P T D s := by
      obtain ⟨R,W,hR,hW,hi,ha⟩ := hl D hD x hx
      exact last_cell hm (mem_corners.mp hx).1 hR hW hi ha ht
    have hme (x : Cell) (_ : x ∈ corners D) : MeasurableSet (endsAt T D t x) :=
      (measurableSet_lt (measurable_finish hm _) (hm x)).inter
        (measurableSet_le (hm x) measurable_const)
    rw [ite_eq_right h.ne_empty,zero_add,completion,
      measureReal_congr (finish_event h (hp D hD) (fun x hx => (hc x hx).1) t),
      measureReal_biUnion_finset (pairwise_endsAt T D t) hme]
    simp only [rate]
    rw [intervalIntegral.integral_finsetSum (f := fun x s =>
      completion P T (D.erase x) s - completion P T D s) (fun _ _ =>
        (completion_mono _).intervalIntegrable.sub (completion_mono _).intervalIntegrable)]
    exact Finset.sum_congr rfl fun x hx => (hc x hx).2
  have hc (D : Shape) (hD : Fits u N D) : ContinuousOn (completion P T D) (Ici 0) := by
    have h := intervalIntegral.continuous_primitive (rate_intervalIntegrable (P := P) (T := T) D) 0
    exact (continuous_const.add h).continuousOn.congr fun t ht => he D hD t ht
  intro D hD
  refine ⟨by simpa using he D hD 0 le_rfl,hc D hD,fun t ht => ?_⟩
  have hr : ContinuousOn (rate (completion P T) D) (Ioi 0) := by
    apply continuousOn_finsetSum
    intro x hx
    exact ((hc _ (hD.erase hx)).sub (hc D hD)).mono Ioi_subset_Ici_self
  have hd := intervalIntegral.integral_hasDerivAt_right (rate_intervalIntegrable D 0 t)
    (hr.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hr.continuousAt (Ioi_mem_nhds ht))
  refine (hd.const_add (if D = ∅ then 1 else 0)).congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds ht] with s hs using he D hD s hs

end

end KPZ.Corner
