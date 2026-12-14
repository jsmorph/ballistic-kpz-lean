module

public import KPZ.Savings.Allowance

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice
noncomputable section

open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {D L : ℕ} {k z : Point} {A B M : ℝ}

open scoped NNReal

variable {R m b : ℕ} {C u v τ : ℝ} {H : ℝ≥0} {g : ℝ → ℝ} {c : Bool}
  {p : Corner} {l : List Point}

def extent (m : ℕ) (τ u v : ℝ) := ⌊2*(m*u+v/m)+4*padding m τ⌋₊

def grid (Z : Point → Ω → ℝ) {R : ℕ} (i : Junction.Class R) (x : Point) :=
  Z (expand R i x)

def total (Z : Point → Ω → ℝ) (R b L : ℕ) (D : ℕ) (A : ℝ) (z : Point)
    (e : Junction.Class R → Point ≃ Point) (x : Point) (n : ℕ) (ω : Ω) :=
  b * ∑ i, allowance (grid Z i) D A (shrink R z) (2*L) (e i) x n ω

omit [MeasurableSpace Ω] in
theorem residue_bound (hm : 0 < m) (hτ : 0 ≤ τ) (hg : LipschitzWith H g) (hA : 0 ≤ A)
    {S : Finset Point} (h : Tour z L S) (hs : Cover (coords c g) τ p u v S)
    (ω : Ω) (hn : ∀ y, 0 ≤ Z y ω) (i : Junction.Class R) :
    ∑ y ∈ S.filter (fun y => residue R y = i), Lattice.high A (Z y ω) ≤
      allowance (grid Z i) (clearance m τ H) A (shrink R z) L
        (perm hm i c g) (corner (project R m p)) (extent m τ u v) ω := by
  let F := S.filter (fun y => residue R y = i)
  let U := F.image (shrink R)
  have he (y : Point) (hy : y ∈ F) : expand R i (shrink R y) = y :=
    expand_shrink (Finset.mem_filter.mp hy).2
  have hi : Set.InjOn (shrink R) (F : Set Point) := by
    intro x hx y hy hxy
    exact (he x hx).symm.trans ((congrArg (expand R i) hxy).trans (he y hy))
  let f (y : Point) := grid Z i y ω
  let d := clearance m τ H
  have hu : Tour (shrink R z) L U := shrink_tour (h.subset (Finset.filter_subset _ _)) R
  have hc : Cover (chart i c g) τ p u v U := hs.residue i
  obtain ⟨n,h₁,h₂⟩ := (hc.subset (retained_subset d f U)).shorten hm hτ hg (retained_apart _ _ _)
  have hx : n ≤ extent m τ u v := Nat.le_floor h₂
  have ha := sum_allowance hu hA ω (Z := grid Z i) (fun _ => hn _) (h₁.mono hx)
  unfold U at ha
  rw [Finset.sum_image hi] at ha
  apply le_trans _ ha
  exact le_of_eq (Finset.sum_congr rfl fun y hy => by rw [grid,he _ hy])

omit [MeasurableSpace Ω] in
theorem list_bound (hm : 0 < m) (hτ : 0 ≤ τ) (hg : LipschitzWith H g) (hA : 0 ≤ A)
    (hl : Valid z L b l) (hs : Cover (coords c g) τ p u v l.toFinset)
    (ω : Ω) (hn : ∀ y, 0 ≤ Z y ω) (R : ℕ) :
    (l.map (fun y => Lattice.high A (Z y ω))).sum ≤
      total Z R b L (clearance m τ H) A z (fun i => perm hm i c g)
        (corner (project R m p)) (extent m τ u v) ω := by
  let f (y : Point) := Lattice.high A (Z y ω)
  have h : (l.map f).sum ≤ b * ∑ y ∈ l.toFinset, f y := by
    rw [Finset.sum_list_map_count,Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hl.2 y)) (high_nonneg hA _)
  apply h.trans
  rw [← Finset.sum_fiberwise l.toFinset (residue R) f,total]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => residue_bound hm hτ hg hA hl.tour hs ω hn i)
    (Nat.cast_nonneg b)

end
end KPZ.Savings
