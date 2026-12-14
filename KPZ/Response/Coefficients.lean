module

public import KPZ.Response.Hybrid

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace PriceList

variable (L : PriceList)

def linearCoef (τ : ℝ) (s t : ℤ) (p : Heights × Heights) :=
  weight τ (L.left τ s p.1) (L.right τ s t p.1 p.2) 0

def quadraticCoef (τ : ℝ) (s t : ℤ) (p : Heights × Heights) :=
  curvature τ (L.left τ s p.1) (L.right τ s t p.1 p.2) 0

@[fun_prop] theorem linearCoef_measurable (τ : ℝ) (s t : ℤ) :
    Measurable (L.linearCoef τ s t) := by
  unfold linearCoef weight
  fun_prop

@[fun_prop] theorem quadraticCoef_measurable (τ : ℝ) (s t : ℤ) :
    Measurable (L.quadraticCoef τ s t) := by
  unfold quadraticCoef curvature weight
  fun_prop

theorem linear_bound (τ : ℝ) (s t : ℤ) (p : Heights × Heights) :
    |L.linearCoef τ s t p| ≤ 1 := by
  obtain ⟨hl,hu⟩ := (L.weights τ s t p.1 p.2).weight_bound τ 0
  exact (abs_of_nonneg hl).trans_le hu

theorem quadratic_bound {τ : ℝ} (hτ : 0 < τ) (s t : ℤ) (p : Heights × Heights) :
    |L.quadraticCoef τ s t p| ≤ 1/τ :=
  (L.weights τ s t p.1 p.2).curvature_bound hτ 0

variable {L} {a b s t : ℤ} {τ : ℝ}

theorem Gap.subgap (h : L.Gap a b) (hs : a ≤ s) (ht : t ≤ b) : L.Gap s t := by
  intro i hi
  exact (h i hi).imp (fun h' => h'.trans hs) (fun h' => ht.trans h')

theorem Gap.const_split (h : L.Gap a b) (hs : a ≤ s) (hb : s < b) (i : ℤ) (hi : i ∈ L.I) :
    L.site i ≤ s ↔ L.site i ≤ a :=
  ⟨fun he => (h i hi).resolve_right (not_le.mpr (he.trans_lt hb)),fun he => he.trans hs⟩

theorem Gap.left_eq (h : L.Gap a b) (hs : a ≤ s) (hb : s < b) (τ : ℝ) (x : Heights) :
    L.left τ s x = L.left τ a x := by
  unfold left
  rw [Finset.filter_congr (h.const_split hs hb)]

theorem Gap.right_eq (h : L.Gap a b) (hs : a ≤ s) (hb : s < b) (τ : ℝ) (t : ℤ)
    (x y : Heights) : L.right τ s t x y =
    L.right τ a a x y * exp (((walk s x - walk a x) - (walk t y - walk a y))/τ) := by
  unfold right
  rw [Finset.filter_congr (fun i hi => not_congr (h.const_split hs hb i hi)),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.exp_add]
  congr 1
  ring

/-- Within a block free of observation sites, replacing the frozen
second derivative costs at most the two partial increments divided by τ². -/
theorem Gap.curvature_change (h : L.Gap a b) (hs : a ≤ s) (hb : s < b)
    (hτ : 0 < τ) (t : ℤ) (x y : Heights) :
    |L.quadraticCoef τ s t (x,y) - L.quadraticCoef τ a a (x,y)| ≤
      |(walk s x - walk a x) - (walk t y - walk a y)| / τ^2 := by
  dsimp only [quadraticCoef]
  rw [h.left_eq hs hb,h.right_eq hs hb]
  simpa only [curvature,weight,zero_div,exp_zero,mul_one] using
    (L.weights τ a a x y).curvature_change hτ
      ((walk s x - walk a x) - (walk t y - walk a y))

theorem Gap.taylor (h : L.Gap s t) (hst : s ≤ t) (hτ : 0 < τ) (x y : Heights) :
    |(L.hybrid τ t (x,y) - L.hybrid τ s (x,y)) -
      L.linearCoef τ s t (x,y) * (walk t x - walk s x) +
      L.linearCoef τ s t (x,y) * (walk t y - walk s y) -
      L.quadraticCoef τ s t (x,y) / 2 * ((walk t x - walk s x)^2 - (walk t y - walk s y)^2)| ≤
      (|walk t x - walk s x|^3 + |walk t y - walk s y|^3) / τ^2 := by
  have he := (L.weights τ s t x y).taylor_bound hτ
  rw [← h.post hst,← L.pre s t,add_div]
  dsimp only [step,linearCoef,quadraticCoef]
  have hx := he (walk t x - walk s x)
  have hy := he (walk t y - walk s y)
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

end PriceList

end Response

end
end KPZ
