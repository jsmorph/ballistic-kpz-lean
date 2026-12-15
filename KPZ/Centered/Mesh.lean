module

public import KPZ.Centered.Secant
public import KPZ.Centered.Row

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

variable {t : ℝ≥0} {D C p : ℝ} {m k : ℕ} {i j a b x y : ℤ}

structure Mesh (t : ℝ≥0) (D C : ℝ) where
  I : Box
  m : ℕ
  pos : 0 < m
  size : m ≤ cellSize t
  cover : ∀ x : ℤ, |(x:ℝ)| ≤ D*spatialWidth t → ∃ i ∈ I, x ∈ cell m i
  localize : m = 1 ∨
    ((∀ i ∈ I, ∀ x ∈ cell m i, |(x:ℝ)| ≤ t/4) ∧
    ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ cell m i, ∀ y ∈ cell m j, ∀ a ∈ cell m i, ∀ b ∈ cell m j,
      |B t (b-a) - B t (y-x)| ≤ C * beta t)

private theorem cell_close (hx : x ∈ cell m i) (ha : a ∈ cell m i) :
    |(x:ℝ)-a| ≤ m := by
  rw [cell,Finset.mem_Ico] at hx ha
  rw [← Int.cast_sub,← Int.cast_abs]
  exact_mod_cast (show |x-a| ≤ (m:ℤ) by rw [abs_le]; omega)

private theorem cell_range (ht : 0 < t) (hD : 1 ≤ D) (hk : 1 ≤ (k:ℝ))
    (hs : (k:ℝ)*m ≤ spatialWidth t)
    (hi : i ∈ band 0 (3*D*k)) (hx : x ∈ cell m i) :
    |(x:ℝ)| ≤ 4*D*spatialWidth t := by
  rw [mem_band,sub_zero] at hi
  have hD₀ := zero_lt_one.trans_le hD
  have hw := spatialWidth_pos ht
  have he : (m:ℝ) ≤ spatialWidth t := (le_mul_of_one_le_left (Nat.cast_nonneg _) hk).trans hs
  have h₁ : i*(m:ℤ) ∈ cell m i := by
    rw [cell,Finset.mem_Ico] at hx ⊢
    omega
  have h₂ := cell_close hx h₁
  rw [Int.cast_mul,Int.cast_natCast] at h₂
  have h₃ := abs_sub_abs_le_abs_sub (x:ℝ) (i*m)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at h₃
  linarith only [h₂,h₃,he,mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left hs hD₀.le,le_mul_of_one_le_left hw.le hD]

private theorem mean_nearby (ht : 0 < t) (hD : 1 ≤ D) (hk : 1 ≤ (k:ℝ))
    (hs : (k:ℝ)*m ≤ spatialWidth t)
    (hi : i ∈ band 0 (3*D*k)) (hj : j ∈ band 0 (3*D*k))
    (hx : x ∈ cell m i) (hy : y ∈ cell m j) (ha : a ∈ cell m i) (hb : b ∈ cell m j) :
    |((y-x:ℤ):ℝ)| + k * |((b-a:ℤ):ℝ)-((y-x:ℤ):ℝ)| ≤ 10*D*spatialWidth t := by
  have h₁ := cell_range ht hD hk hs hi hx
  have h₂ := cell_range ht hD hk hs hj hy
  have h₃ : |((b-a:ℤ):ℝ)-((y-x:ℤ):ℝ)| ≤ 2*m := by
    rw [Int.cast_sub,Int.cast_sub,show (b:ℝ)-a-((y:ℝ)-x) = ((b:ℝ)-y)-((a:ℝ)-x) by ring]
    exact (abs_sub _ _).trans (by linarith only [cell_close hb hy,cell_close ha hx])
  simp only [Int.cast_sub] at h₃ ⊢
  linarith only [h₁,h₂,hs,abs_sub (y:ℝ) x,
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg k),
    le_mul_of_one_le_left (spatialWidth_pos ht).le hD]

private theorem mesh_exists (ht : 0 < t) (hD : 1 ≤ D) (hp : 1 ≤ p)
    (h : (t:ℝ) ≤ D^p ∨ 10*D*spatialWidth t ≤ t/4 ∧
      MeanBound t (10*D*spatialWidth t) C ⌈D^p⌉₊) :
    ∃ M : Mesh t D (C+1), (M.I.card:ℝ) ≤ 13*D^(p+1) := by
  let k := ⌈D^p⌉₊
  let W := spatialWidth t
  let m := max 1 ⌊W/k⌋₊
  have hm : 0 < m := Nat.succ_le_iff.mp (le_max_left _ _)
  have hD₀ := zero_lt_one.trans_le hD
  have hw : 0 < W := spatialWidth_pos ht
  have hr : 1 ≤ D^p := one_le_rpow hD (zero_le_one.trans hp)
  have hk : 1 ≤ (k:ℝ) := hr.trans (Nat.le_ceil _)
  have hk₀ := zero_lt_one.trans_le hk
  have hk' : (k:ℝ) < D^p+1 := Nat.ceil_lt_add_one (by positivity)
  have hm₀ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have h₀ : W ≤ (k:ℝ)*(2*m) := by
    rw [mul_comm,← div_le_iff₀ hk₀]
    linarith only [hm₀,Nat.lt_floor_add_one (W/k),(Nat.cast_le (α := ℝ)).mpr
      (show ⌊W/k⌋₊ ≤ m from le_max_right _ _)]
  have h₁ (hb : m ≠ 1) : (k:ℝ)*m ≤ W := by
    have he : m = ⌊W/k⌋₊ := max_eq_right (by unfold m at hb;omega)
    rw [he,mul_comm,← le_div_iff₀ hk₀]
    exact Nat.floor_le (by positivity)
  let I := band 0 (3*D*k)
  have hg : m ≤ cellSize t := by
    by_cases he : m = 1
    · rw [he]; exact cellSize_pos ht
    exact Nat.cast_le (α := ℝ) |>.mp ((le_mul_of_one_le_left (Nat.cast_nonneg _) hk).trans
      ((h₁ he).trans (Nat.le_ceil W)))
  have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
  refine ⟨⟨I,m,hm,hg,?_,?_⟩,?_⟩
  · intro x hx
    refine ⟨x/m,?_,mem_cell hm x⟩
    exact index_bound hD hk hm' (by rw [Int.cast_natCast];exact h₀) hx
  · by_cases he : m = 1
    · exact Or.inl he
    have h₃ := h₁ he
    rcases h with h|⟨h,hs⟩
    · have hl : W ≤ (k:ℝ) := (spatialWidth_le _).trans (h.trans (Nat.le_ceil _))
      have hl' : (m:ℝ) ≤ 1 := le_of_mul_le_mul_left (by rw [mul_one];exact h₃.trans hl) hk₀
      exact (he (by exact_mod_cast hl'.antisymm hm₀)).elim
    right
    refine ⟨?_,?_⟩
    · intro i hi x hx
      have hr' := cell_range ht hD hk h₃ hi hx
      linarith only [h,hr',mul_pos hD₀ hw]
    intro i hi j hj x hx y hy a ha b hb
    apply hs.difference (mean_nearby ht hD hk h₃ hi hj hx hy ha hb)
    rw [abs_sub_comm]
    exact mean_nearby ht hD hk h₃ hi hj ha hb hx hy
  · change (I.card:ℝ) ≤ _
    apply (card_band 0 (by positivity : 0 ≤ 3*D*k)).trans
    rw [rpow_add hD₀,rpow_one]
    linarith only [mul_le_mul_of_nonneg_left hk'.le hD₀.le,
      le_mul_of_one_le_right hD₀.le hr,hD]

theorem Regime.mesh (R : Regime) (hw : WindowTail) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ D : ℝ, 1 ≤ D →
      ∃ M : Mesh t D C, (M.I.card:ℝ) ≤ 13*D^p := by
  obtain ⟨C,p,hC,hp,h⟩ := R.local_means hw
  refine ⟨C+1,p+1,by linarith,by linarith,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t h ht D hD
  exact mesh_exists ht hD hp (h D hD)

end
end KPZ.Centered
