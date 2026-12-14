module

public import KPZ.Junction.SavingTail
public import KPZ.Comparison.Copies

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty KPZ.Lattice ProbabilityTheory

abbrev Class (R : ℕ) := Fin (R+1) × Fin (R+1)

def shrink (R : ℕ) (x : Point) : Point := (x.1/↑(R+1:ℕ),x.2/↑(R+1:ℕ))

def expand (R : ℕ) (i : Class R) (x : Point) : Point :=
  (i.1.val+↑(R+1:ℕ)*x.1,i.2.val+↑(R+1:ℕ)*x.2)

variable {R L : ℕ} {x y z : Point} {i : Class R}

theorem expand_far (R : ℕ) (i : Class R) :
    Pairwise (fun x y => R < distance (expand R i x) (expand R i y)) := by
  intro x y hne
  by_contra! h
  rw [distance_bounds,expand,expand] at h
  exact hne (Prod.ext (distinct_multiple (Nat.lt_succ_self _) h.1).symm
    (distinct_multiple (Nat.lt_succ_self _) h.2).symm)

theorem digit_add (R : ℕ) (a : ℤ) :
    ((digit R a).val:ℤ) + ↑(R+1:ℕ)*(a/↑(R+1:ℕ)) = a := by
  rw [digit,Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),Int.emod_add_mul_ediv]

theorem expand_shrink (h : residue R x = i) : expand R i (shrink R x) = x := by
  subst i
  exact Prod.ext (digit_add _ _) (digit_add _ _)

private theorem quotient_bound {d : ℤ} (hd : 0 < d) (x y : ℤ) :
    y/d - x/d ≤ (y-x).natAbs := by
  have h₁ : y ≤ x+((y-x).natAbs:ℤ)*d := by
    have h : ((y-x).natAbs:ℤ) ≤ ((y-x).natAbs:ℤ)*d :=
      le_mul_of_one_le_right (by positivity) (by omega)
    omega
  have h₂ := Int.ediv_le_ediv hd h₁
  rw [Int.add_mul_ediv_right _ _ hd.ne'] at h₂
  omega

theorem shrink_step (R : ℕ) (x y : Point) : step (shrink R x) (shrink R y) ≤ step x y := by
  have h : 0 < ((R+1:ℕ):ℤ) := by positivity
  have := quotient_bound h x.1 y.1
  have := quotient_bound h y.1 x.1
  have := quotient_bound h x.2 y.2
  have := quotient_bound h y.2 x.2
  simp only [step,shrink]
  omega

theorem shrink_tour {S : Finset Point} (h : Tour z L S) (R : ℕ) :
    Tour (shrink R z) L (S.image (shrink R)) := by
  induction h with
  | empty => rw [Finset.image_empty]; exact .empty _ _
  | @cons x y L n S _ _ hl ih =>
    rw [Finset.image_insert]
    exact ih.with_site (by have := shrink_step R x y; omega)

theorem residue_maximum (i : Class R) (f : Point → ℝ) (S : Finset Point) (z : Point) (L : ℕ) :
    maximum (S.filter fun y => residue R y = i) z L f ≤
      greedy (shrink R z) L (fun x => f (expand R i x)) := by
  apply maximum_le
  intro T ht h
  have he (x : Point) (hx : x ∈ T) : expand R i (shrink R x) = x :=
    expand_shrink (Finset.mem_filter.mp (ht hx)).2
  have hs := shrink_tour h R
  have hi : Set.InjOn (shrink R) (T : Set Point) := by
    intro x hx y hy hxy
    exact (he x hx).symm.trans ((congrArg (expand R i) hxy).trans (he y hy))
  have hu := hs.le_maximum hs.subset_ball (fun x => f (expand R i x))
  rw [Finset.sum_image hi] at hu
  exact (Finset.sum_congr rfl (fun x hx => congrArg f (he x hx).symm)).le.trans hu

theorem split_bestList (R : ℕ) {f : Point → ℝ} (hf : ∀ x, 0 ≤ f x) (z : Point) (L b : ℕ) :
    bestList z L b f ≤ b * ∑ i : Class R, greedy (shrink R z) (2*L) (fun x => f (expand R i x)) :=
  (bestList_le hf).trans (mul_le_mul_of_nonneg_left ((split_classes (residue R) _ _ _ f).trans
    (Finset.sum_le_sum fun _ _ => residue_maximum _ _ _ _ _)) (Nat.cast_nonneg _))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Point → Ω → ℝ}

theorem separated_indep (h : RangeBound μ Z R) {f : Point → Point}
    (hf : Pairwise (fun x y => R < distance (f x) (f y))) :
    iIndepFun (fun x => Z (f x)) μ := by
  rw [iIndepFun_iff_finset]
  intro s
  have hx : (↑(s.image f) : Set Point).Pairwise (fun x y => R < distance x y) := by
    intro x hx y hy hne
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact hf (fun he => hne (congrArg f he))
  let g : s → ↥(s.image f) := fun x => ⟨f x.val,Finset.mem_image_of_mem _ x.prop⟩
  have hg : Function.Injective g := by
    intro x y he
    have hh : f x.val = f y.val := congrArg Subtype.val he
    apply Subtype.ext
    by_contra hne
    have := hf hne
    simp [hh,distance] at this
  have hh := iIndepFun.precomp hg (h _ hx)
  exact hh

theorem residue_indep (h : RangeBound μ Z R) (i : Class R) :
    iIndepFun (fun x => Z (expand R i x)) μ := separated_indep h (expand_far R i)

end
end KPZ.Junction
