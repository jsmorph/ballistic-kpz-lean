module

public import KPZDirectedLandscape.KPZFixedPoint.Scatter.TerminalWeights

@[expose] public section

namespace KPZ.AiryOne.Reflection

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped Classical NNReal ENNReal
noncomputable section

open KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint

def radius (n : ℕ) : ℝ := n+1

theorem radius_ge (n : ℕ) : 1 ≤ radius n := by unfold radius; simp
theorem radius_pos (n : ℕ) : 0 < radius n := zero_lt_one.trans_le (radius_ge n)

theorem radius_limit : Tendsto radius atTop atTop :=
  tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (fun _ => (lt_add_one _).le) tendsto_natCast_atTop_atTop

def sites (n : ℕ) : Finset ℝ :=
  (Finset.Icc (-((n:ℤ)+1)^2) (((n:ℤ)+1)^2)).image fun j : ℤ => (j:ℝ)/radius n

theorem mem_sites {n : ℕ} {x : ℝ} :
    x ∈ sites n ↔ ∃ j : ℤ, |(j:ℝ)| ≤ radius n ^ 2 ∧ x = (j:ℝ)/radius n := by
  simp only [sites,Finset.mem_image,Finset.mem_Icc]
  apply exists_congr
  intro j
  rw [abs_le,eq_comm (a := x)]
  unfold radius
  exact and_congr_left' (by exact_mod_cast Iff.rfl)

def flat (n : ℕ) : FiniteWedge where
  sites := sites n
  nonempty := ⟨0,mem_sites.mpr ⟨0,by simp [sq_nonneg],by simp⟩⟩
  height := fun _ => 0

@[simp] theorem height (n : ℕ) (i : (flat n).sites) : (flat n).height i = 0 := rfl

theorem support_zero (n : ℕ) : (0:ℝ) ∈ (flat n).sites :=
  mem_sites.mpr ⟨0,by simp [sq_nonneg],by simp⟩

theorem support_radius (n : ℕ) : radius n ∈ (flat n).sites := by
  refine mem_sites.mpr ⟨((n:ℤ)+1)^2,?_,?_⟩
  · push_cast
    rw [abs_of_nonneg (sq_nonneg _)]
    exact le_rfl
  push_cast
  exact (eq_div_iff (radius_pos n).ne').mpr (by unfold radius; ring)

variable {n : ℕ} {x : ℝ}

theorem support_neg (h : x ∈ (flat n).sites) : -x ∈ (flat n).sites := by
  obtain ⟨j,hj,rfl⟩ := mem_sites.mp h
  exact mem_sites.mpr ⟨-j,by simpa using hj,by simp [neg_div]⟩

theorem support_bound (h : x ∈ (flat n).sites) : |x| ≤ radius n := by
  obtain ⟨j,hj,rfl⟩ := mem_sites.mp h
  rw [abs_div,abs_of_pos (radius_pos n),div_le_iff₀ (radius_pos n),← sq]
  exact hj

@[simp] theorem wedge_radius (n : ℕ) : wedgeRadius (flat n) = radius n := by
  unfold wedgeRadius
  apply le_antisymm
  · apply Finset.max'_le
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|h
    · exact (radius_pos _).le
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    exact support_bound hy
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨radius n,support_radius n,abs_of_pos (radius_pos n)⟩))

@[simp] theorem grid_eq (n : ℕ) : wedgeGrid (flat n) = (flat n).sites := by
  simp [wedgeGrid,support_radius,support_neg (support_radius _)]

theorem card_bound (n : ℕ) : ((flat n).sites.card : ℝ) ≤ 2*(radius n)^2 + 1 := by
  let m : ℤ := ((n:ℤ)+1)^2
  have hm : 0 ≤ m + 1 - -m := by have : 0 ≤ m := sq_nonneg _; omega
  have he : ((Finset.Icc (-m) m).card : ℝ) = 2*(radius n)^2 + 1 := by
    rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg hm]
    unfold m radius
    push_cast
    ring
  rw [← he]
  apply Nat.cast_le.mpr
  exact (Finset.card_image_le (s := Finset.Icc (-m) m)
    (f := fun j => (j:ℝ)/radius n))

theorem dense (x : ℝ) : ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 x) ∧
    ∀ᶠ n in atTop, y n ∈ (flat n).sites := by
  let y (n : ℕ) := (⌊x*radius n⌋:ℝ) / radius n
  have ht : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε]
      with n hn
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (b := 1/radius n) ?_ hn
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ (radius_pos n)).mpr (Int.floor_le _))),
      neg_sub,sub_le_iff_le_add',← add_div,le_div_iff₀ (radius_pos n)]
    linarith only [Int.lt_floor_add_one (x*radius n)]
  refine ⟨y,ht,?_⟩
  filter_upwards [ht.abs.eventually_lt_const (lt_add_one _),
    radius_limit.eventually_ge_atTop (|x|+1)] with n hn hr
  refine mem_sites.mpr ⟨⌊x*radius n⌋,?_,rfl⟩
  have he := hn.le.trans hr
  unfold y at he
  rwa [abs_div,abs_of_pos (radius_pos n),div_le_iff₀ (radius_pos n),← sq] at he

end
end KPZ.AiryOne.Reflection
