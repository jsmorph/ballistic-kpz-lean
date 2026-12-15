module

public import KPZ.Response.TubeTail

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields

namespace Diameter

variable {a S N : ℝ≥0} {A D E : ℝ} {R : ℕ} {x y : ℤ} {ξ : Timeline}

def spread (a N : ℝ≥0) (A : ℝ) (R : ℕ) :=
  {ξ : Timeline | ∃ x y, Eligible a N A x ξ ∧ Eligible a N A y ξ ∧ R < (x-y).natAbs}

theorem spread_measurable (a N : ℝ≥0) (A : ℝ) (R : ℕ) : MeasurableSet (spread a N A R) := by
  simp only [spread,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (eligible_measurable _ _ _ _).inter
      ((eligible_measurable _ _ _ _).inter (MeasurableSet.const _))

def span (D : ℝ) (t : ℝ≥0) := ⌈D*spatialWidth t⌉₊

def centers (N S : ℝ≥0) := window 0 ⌈1+(N:ℝ)/S⌉₊

theorem Eligible.mono (h : Eligible a N A x ξ) (he : A ≤ E) : Eligible a N E x ξ := by
  obtain ⟨k,hk,hs⟩ := h
  exact ⟨k,hk,hs.trans (add_le_add_right he _)⟩

theorem Controlled.point (h : Controlled a N D ξ) (ha : 0 < a) (hN : a ≤ N) (hD : 0 < D)
    (hA : A ≤ beta a) (hx : Eligible a N A x ξ) : |(x:ℝ)| ≤ D*spatialWidth N :=
  (h.1 _ (hx.mono hA)).trans (mul_le_mul_of_nonneg_left (spatialWidth_mono ha hN) hD.le)

theorem Controlled.mem (h : Controlled a N D ξ) (ha : 0 < a) (hN : a ≤ N) (hD : 0 < D)
    (hA : A ≤ beta a) (hx : Eligible a N A x ξ) : x ∈ window 0 (span D N) := by
  rw [Ramp.window_iff,Int.cast_zero,sub_zero]
  exact (h.point ha hN hD hA hx).trans (Nat.le_ceil _)

theorem cover (hS : 0 < S) (hN : S ≤ N) (hD : 0 < D) (hx : |(x:ℝ)| ≤ D*spatialWidth N) :
    ∃ j ∈ centers N S, (x - j * (span D S:ℤ)).natAbs ≤ span D S := by
  have hs := spatialWidth_pos hS
  have hn := spatialWidth_pos (hS.trans_le hN)
  have hm : 0 < span D S := Nat.ceil_pos.mpr (mul_pos hD hs)
  have h := mem_cell hm x
  have hj := cell_index_bound hm h (mul_pos hD hs) (Nat.le_ceil _)
  have hw := (spatialWidth_ratio hS hN).1
  have hs' := NNReal.coe_pos.mpr hS
  have hn' := NNReal.coe_pos.mpr (hS.trans_le hN)
  have h₁ : spatialWidth N ≤ (N:ℝ)/S*spatialWidth S := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hs']
    rw [div_le_div_iff₀ hn' hn] at hw
    linarith only [hw]
  have h₂ : |(x:ℝ)| / (D*spatialWidth S) ≤ (N:ℝ)/S := by
    rw [div_le_iff₀ (by positivity),mul_left_comm]
    exact hx.trans (mul_le_mul_of_nonneg_left h₁ hD.le)
  refine ⟨x/(span D S:ℤ),?_,?_⟩
  · rw [centers,mem_window,sub_zero,← Nat.cast_le (α := ℝ),cast_abs_int]
    exact (hj.trans (add_le_add_right h₂ _)).trans (Nat.le_ceil _)
  · rw [cell,Finset.mem_Ico] at h
    omega

theorem Tube.inside (h : Tube a S N x D ξ) {z : ℤ}
    (hx : (x-z).natAbs ≤ R) (he : D*beta S ≤ E) :
    ∃ w, FollowsFree a S N x ξ w ∧ inside (window z (R+span D S)) x w ∧
      speed*S-E ≤ score w := by
  obtain ⟨w,hw,hs,hv⟩ := h
  refine ⟨w,hw,?_,(sub_le_sub_left he _).trans hs⟩
  apply inside.of_visits
  intro y hy
  have hh : y ∈ window x (span D S) := Ramp.window_iff.mpr
    ((hv _ hy).trans (Nat.le_ceil _))
  rw [mem_window] at hh ⊢
  omega

theorem Tube.outside (h : Tube a S N y D ξ) {z : ℤ}
    (hx : (x-z).natAbs ≤ span D S) (hy : 7*span D S < (x-y).natAbs) :
    ∃ v, FollowsFree a S N y ξ v ∧ ∀ i, visits y v i → i ∉ window z (2*(2*span D S)) := by
  obtain ⟨v,hv,_,hh⟩ := h
  refine ⟨v,hv,?_⟩
  intro i hi hin
  have hy' : i ∈ window y (span D S) := Ramp.window_iff.mpr
    ((hh _ hi).trans (Nat.le_ceil _))
  rw [mem_window] at hin hy'
  omega

theorem spread_subset (ha : 0 < a) (hS : 0 < S) (hN : a+S ≤ N) (hD : 0 < D)
    (hA : A ≤ beta a) (he : D*beta S ≤ E) :
    spread a N A (7*span D S) ⊆
      {ξ | ¬Controlled a N D ξ} ∪
      (⋃ x ∈ window 0 (span D N), {ξ | ¬Tube a S N x D ξ}) ∪
      ⋃ j ∈ centers N S, dividedPaths a S N A E (j*(span D S:ℤ)) (2*span D S) := by
  rintro ξ ⟨x,y,hx,hy,hd⟩
  by_cases h : Controlled a N D ξ
  · have h₁ := (le_add_of_nonneg_right hS.le).trans hN
    have h₂ := (le_add_of_nonneg_left ha.le).trans hN
    by_cases hx' : Tube a S N x D ξ
    · by_cases hy' : Tube a S N y D ξ
      · right
        obtain ⟨j,hj,hc⟩ := cover hS h₂ hD (h.point ha h₁ hD hA hx)
        obtain ⟨w,hw,hi,hs⟩ := hx'.inside hc he
        obtain ⟨v,hv,ho⟩ := hy'.outside hc hd
        rw [← two_mul] at hi
        exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨hj,⟨x,w,hx,hw,hi,hs⟩,y,v,hy,hv,ho⟩⟩
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
        ⟨h.mem ha h₁ hD hA hy,hy'⟩⟩))
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
      ⟨h.mem ha h₁ hD hA hx,hx'⟩⟩))
  exact Or.inl (Or.inl h)

theorem spread_bound {b p : ℝ} (ha : 0 < a) (hS : 0 < S) (hN : a+S ≤ N) (hD : 0 < D)
    (hA : A ≤ beta a) (he : D*beta S ≤ E) (hc : process.real {ξ | ¬Controlled a N D ξ} ≤ b)
    (ht : process.real {ξ | ¬Controlled S (N-a) D ξ} ≤ b)
    (hd : ∀ z, process.real (dividedPaths a S N A E z (2*span D S)) ≤ p) :
    process.real (spread a N A (7*span D S)) ≤
      ((window 0 (span D N)).card+1:ℝ)*b + (centers N S).card*p := by
  have h₁ := (le_add_of_nonneg_right hS.le).trans hN
  apply (measureReal_mono (spread_subset ha hS hN hD hA he)).trans
  apply (measureReal_union_le _ _).trans
  refine add_le_add ((measureReal_union_le _ _).trans ?_) ?_
  · rw [add_mul,one_mul,add_comm _ b]
    refine add_le_add hc ((measureReal_biUnion_finset_le _ _).trans ?_)
    have h (x : ℤ) : process.real {ξ | ¬Tube a S N x D ξ} ≤ b :=
      (tube_failure h₁ x _ _).trans ((measureReal_mono
        (show {ξ | ¬Tube 0 S (N-a) 0 D ξ} ⊆ {ξ | ¬Controlled S (N-a) D ξ} from
          fun _ hn h => hn h.2)).trans ht)
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s := window 0 (span D N)) (fun x _ => h x)
  · apply (measureReal_biUnion_finset_le _ _).trans
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum
      (s := centers N S) (fun j _ => hd (j*(span D S:ℤ)))

end Diameter

end Response

end
end KPZ
