module

public import KPZ.Response.ClippedWeights

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks Intervals

variable {p : Slices} {x y z j : ℤ}

theorem Prizes.Last.erase {J : Prizes} (h : J.Last x (before j p)) (hp : Marked p)
    (hx : x ≠ j) : J.Last x p := by
  have ht : J.through x (before j p) = J.through x p := by
    rw [through,through,flat_before_eq hp hx]
    rfl
  have he : J.free (join (before j p)) = J.free (join p) :=
    le_antisymm (WithBot.coe_le_coe.mp (h.1.symm.trans_le
      (ht.trans_le (J.through_le_free hp.legal x)))) (J.free_mono_ring hp j)
  refine ⟨ht.symm.trans (h.1.trans (congrArg _ he)),fun y hy => h.2 y ?_⟩
  have hm : flatLevel y p.2 ≤ flatLevel y (before j p).2 := by
    by_cases hj : y = j
    · subst y
      have := (Link.stay j).continue_le hp
      norm_num at this
      linarith
    · exact (flat_before_eq hp hj).ge
  apply le_antisymm (J.through_le_free (hp.before j) y)
  rw [he,← hy]
  exact add_le_add_right (WithBot.coe_le_coe.mpr hm) _

namespace Experiment

variable {e : Experiment κ} {b L : ℝ}

private theorem seam_le (he : e.Separated) (hp : Marked p)
    (hx : e.Seam x b p.1) (hy : e.Seam y b p.1) : y ≤ x := by
  by_contra! hn
  exact hx.upper (lower_mono he hp.1.1 hp.legal.left (by omega : x+1 ≤ y)
    (active_iff.mpr (Or.inl hy.left)) hy.lower)

theorem Seam.unique (he : e.Separated) (hp : Marked p)
    (hx : e.Seam x b p.1) (hy : e.Seam y b p.1) : x = y :=
  le_antisymm (seam_le he hp hy hx) (seam_le he hp hx hy)

private theorem sum_single {F : ℤ → ℝ} {B : ℝ} (S : Box) (hB : 0 ≤ B)
    (hf : ∀ z, 0 ≤ F z) (hu : ∀ z, F z ≤ B)
    (hs : ∀ x y, 0 < F x → 0 < F y → x = y) : ∑ z ∈ S, F z ≤ B := by
  by_cases h : ∃ x ∈ S, 0 < F x
  · obtain ⟨x,hx,hf'⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx (fun y _ hy =>
      le_antisymm (not_lt.mp (fun h => hy (hs y x h hf'))) (hf y))]
    exact hu _
  · exact (Finset.sum_nonpos (fun i hi => not_lt.mp (fun h' => h ⟨i,hi,h'⟩))).trans hB

theorem Y_sum_bound (e : Experiment κ) (hp : Marked p) (S : Box) : ∑ z ∈ S, e.Y z p ≤ 2 := by
  have hm (j z : ℤ) : e.mergerTerm j z p ≤ 1 := by
    simp [mergerTerm,Set.indicator]
    split <;> norm_num
  unfold Y
  rw [Finset.sum_add_distrib,← one_add_one_eq_two]
  refine add_le_add (sum_single _ zero_le_one (fun _ => e.mergerTerm_nonneg _ _ _)
    (fun _ => hm _ _) ?_) (sum_single _ zero_le_one (fun _ => e.mergerTerm_nonneg _ _ _)
      (fun _ => hm _ _) ?_)
  · intro x y hx hy
    have h₁ := (mergerTerm_pos hx).2.1.erase hp (by omega)
    have h₂ := (mergerTerm_pos hy).2.1.erase hp (by omega)
    have := h₁.unique h₂
    omega
  · intro x y hx hy
    exact ((mergerTerm_pos hx).1.erase hp (by omega)).unique
      ((mergerTerm_pos hy).1.erase hp (by omega))

theorem truncatedX_sum_bound (he : e.Separated) (hp : Marked p) (hL : 0 ≤ L) (S : Box) :
    ∑ z ∈ S, e.truncatedX L z p ≤ 4*L^2 := by
  have hi : Integrable ((e.priceBand p L).indicator (fun _ => 2*L)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hF (z : ℤ) (_ : z ∈ S) := e.truncatedDensity_integrable hL z p
  unfold truncatedX
  rw [← integral_finsetSum _ hF]
  refine (integral_mono (integrable_finsetSum _ hF) hi ?_).trans_eq ?_
  · intro b
    have h (x : ℤ) (hx : 0 < e.truncatedDensity L x b p) : e.Seam x b p.1 := by
      by_contra hn
      simp [truncatedDensity,capped,hn] at hx
    exact sum_single _ (Set.indicator_nonneg (fun _ _ => by positivity) _)
      (fun z => e.truncatedDensity_nonneg hL z b p) (fun z => e.truncatedDensity_bound hL z b p)
      (fun _ _ hx hy => Seam.unique he hp (h _ hx) (h _ hy))
  · rw [priceBand,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
      volume_real_Icc,max_eq_left (by linarith)]
    ring

/-- At a fixed cut, the seam is unique at each price.  Each of the two
orientations of a first merger is also supported at most at one site. -/
theorem cut_mass (he : e.Separated) (hp : Marked p) (hL : 1 ≤ L) (S : Box) :
    ∑ z ∈ S, (e.truncatedX L z p + e.Y z p) ≤ 6*L^2 := by
  rw [Finset.sum_add_distrib]
  linarith only [truncatedX_sum_bound he hp (zero_le_one.trans hL) S,e.Y_sum_bound hp S,
    one_le_pow₀ hL (n := 2)]

end Experiment

end Response

end
end KPZ
