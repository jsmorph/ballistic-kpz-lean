module

public import KPZ.Encounter.Divided
public import KPZ.Response.Spread

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration Fields
open Response.Diameter

variable {J : Prizes} {a S N : ℝ≥0} {A D E : ℝ} {x : ℤ} {ξ : Timeline}

def Supported (J : Prizes) (W : ℝ) := ∀ i ∈ J.indices, |(J.site i:ℝ)| ≤ W

theorem Supported.mono {V W : ℝ} (h : Supported J V) (h' : V ≤ W) :
    Supported J W := fun i hi => (h i hi).trans h'

def Guard (a S N : ℝ≥0) (D : ℝ) (z : ℤ) (ξ : Timeline) :=
  Controlled a N (D/2) (spaceMap (Equiv.addRight z) ξ) ∧ Tube a S N z D ξ

theorem guard_failure {b : ℝ} (ha : a ≤ N) (hS : 0 < S) (hD : 0 < D)
    (hc : process.real {ξ | ¬Controlled a N (D/2) ξ} ≤ b)
    (ht : process.real {ξ | ¬Controlled S (N-a) (D/2) ξ} ≤ b) (z : ℤ) :
    process.real {ξ | ¬Guard a S N D z ξ} ≤ 2*b := by
  have hm : MeasurableSet {ξ | Controlled a N (D/2) ξ} := by
    simp only [Controlled,Set.ofPred_and,Set.ofPred_forall,imp_iff_or_not,Set.ofPred_or]
    exact (MeasurableSet.iInter fun _ =>
      (MeasurableSet.const _).union (Diameter.eligible_measurable _ _ _ _).compl).inter
      (tube_measurable _ _ _ _ _)
  rw [two_mul]
  have hh := (spaceMap_law (Equiv.addRight z)).measureReal_preimage
    (s := {ξ | ¬Controlled a N (D/2) ξ}) hm.compl.nullMeasurableSet
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add (hh.trans_le hc)
    ((tube_failure ha z S (D/2)).trans ((measureReal_mono (show
      {ξ | ¬Tube 0 S (N-a) 0 (D/2) ξ} ⊆ {ξ | ¬Controlled S (N-a) (D/2) ξ}
        from fun _ hn h => hn h.2)).trans ht))))
  refine measureReal_mono ?_
  intro ξ hn
  by_contra h
  exact hn ⟨of_not_not (fun h' => h (Or.inl h')),Tube.mono
    (of_not_not (fun h' => h (Or.inr h'))) hS (half_le_self hD.le)⟩

theorem point (ha : 0 < a) (hN : a ≤ N) (hD : 0 < D) (hA : A ≤ beta a)
    (hs : Supported J (D/2*spatialWidth N)) (he : Eligible J a N A x ξ)
    (h : ∀ z ∈ window 0 (span D N), Guard a S N D z ξ) :
    |(x:ℝ)| ≤ D*spatialWidth N ∧ Tube a S N x D ξ := by
  obtain ⟨_,i,hi,k,hk,he⟩ := he
  have hs' := hs i hi
  have hw := (spatialWidth_pos (ha.trans_le hN)).le
  have hm : ∀ z : ℤ, |(z:ℝ)| ≤ D*spatialWidth N → z ∈ window 0 (span D N) := by
    intro z hz
    rw [Ramp.window_iff,Int.cast_zero,sub_zero]
    exact hz.trans (Nat.le_ceil _)
  have h₁ := (h (J.site i) (hm _ (hs'.trans
    (mul_le_mul_of_nonneg_right (half_le_self hD.le) hw)))).1
  have hh := h₁.point ha hN (half_pos hD) hA (x := x-J.site i)
    ⟨k,by simp only [spaceMap,passageScore_shift,zero_add,sub_add_cancel]; exact hk,
      by
        simp only [spaceMap,seed_shift,zero_add,sub_add_cancel]
        have hu := Prizes.le_free (J := J) hi (ξ (0,N))
        rw [flatLevel] at hu he
        linarith only [hu,he]⟩
  rw [Int.cast_sub] at hh
  have hp : |(x:ℝ)| ≤ D*spatialWidth N := by
    rw [abs_le] at hh hs' ⊢
    constructor <;> linarith
  exact ⟨hp,(h _ (hm _ hp)).2⟩

def spread (J : Prizes) (a N : ℝ≥0) (A : ℝ) (R : ℕ) :=
  {ξ : Timeline | ∃ x y, Eligible J a N A x ξ ∧ Eligible J a N A y ξ ∧ R < (x-y).natAbs}

theorem spread_bound {b p : ℝ} (ha : 0 < a) (hS : 0 < S) (hN : a+S ≤ N) (hD : 0 < D)
    (hA : A ≤ beta a) (he : D*beta S ≤ E) (hs : Supported J (D/2*spatialWidth N))
    (hc : process.real {ξ | ¬Controlled a N (D/2) ξ} ≤ b)
    (ht : process.real {ξ | ¬Controlled S (N-a) (D/2) ξ} ≤ b)
    (hd : ∀ z, process.real (dividedPaths J a S N A E z (2*span D S)) ≤ p) :
    process.real (spread J a N A (7*span D S)) ≤
      ((window 0 (span D N)).card+1:ℝ)*(2*b) + (centers N S).card*p := by
  have h₁ := (le_add_of_nonneg_right hS.le).trans hN
  have h₂ := (le_add_of_nonneg_left ha.le).trans hN
  have hsub : spread J a N A (7*span D S) ⊆
      (⋃ z ∈ window 0 (span D N), {ξ | ¬Guard a S N D z ξ}) ∪
      ⋃ j ∈ centers N S, dividedPaths J a S N A E (j*(span D S:ℤ)) (2*span D S) := by
    rintro ξ ⟨x,y,hx,hy,hd⟩
    by_cases h : ∀ z ∈ window 0 (span D N), Guard a S N D z ξ
    · obtain ⟨hx',hx''⟩ := point ha h₁ hD hA hs hx h
      have hy' := (point ha h₁ hD hA hs hy h).2
      obtain ⟨j,hj,hc⟩ := cover hS h₂ hD hx'
      obtain ⟨w,hw,hi,hs⟩ := hx''.inside hc he
      obtain ⟨v,hv,ho⟩ := hy'.outside hc hd
      rw [← two_mul] at hi
      exact Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨hj,⟨x,w,hx,hw,hi,hs⟩,y,v,hy,hv,ho⟩⟩)
    · push Not at h
      obtain ⟨z,hz,h⟩ := h
      exact Or.inl (Set.mem_biUnion hz h)
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans
  refine add_le_add ((measureReal_biUnion_finset_le _ _).trans ?_)
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  · apply (Finset.sum_le_sum fun z _ => guard_failure h₁ hS hD hc ht z).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg (by norm_num) (measureReal_nonneg.trans hc))
  · simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum
      (s := centers N S) (fun j _ => hd (j*(span D S:ℤ)))

end
end KPZ.Encounter
