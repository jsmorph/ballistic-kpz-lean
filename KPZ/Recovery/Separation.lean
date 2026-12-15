module

public import KPZ.Realize.Uniform
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

namespace KPZ.Recovery

open Filter Junction Hull
open scoped Classical
noncomputable section

variable {U : Ultrafilter ℕ} {C : ℕ → Setup} {J P T : ℕ}
  {κ K D h L ε η u : ℝ} {c : Setup} {ω : Inputs}

theorem from_supports {F : Filter ℕ} (hi : Realize.Interior F C P u)
    (h : ∀ a b : ℝ, Supports F C P a b → a*u-D ≤ b) :
    (u,D) ∈ attainable F C P := by
  by_contra hn
  obtain ⟨f,t,hf,ht⟩ := geometric_hahn_banach_closed_point (Hull.convex F C P)
    (Hull.closed F C P) hn
  let r := f (1,0)
  let q := -f (0,1)
  have he (x y : ℝ) : f (x,y) = r*x - q*y := by
    have hd : (x,y) = x • ((1,0):ℝ × ℝ) + y • ((0,1):ℝ × ℝ) := by ext <;> simp
    rw [hd,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    unfold r q
    ring
  rw [he] at ht
  have hq : 0 < q := by
    obtain ⟨⟨v,a⟩,hv,hu⟩ := hi
    change |u| < v at hu
    have hx := Realize.symmetric_price hv ((abs_nonneg _).trans_lt hu) hu.le
    have hy := hf _ (vertical hx (le_max_left a D))
    rw [he] at hy
    by_contra! hq
    linarith only [hy,ht,mul_le_mul_of_nonpos_left (le_max_right a D) hq]
  have ho : Supports F C P (r/q) (t/q) := by
    rintro ⟨x,y⟩ hx
    have hh := hf _ hx
    rw [he] at hh
    dsimp only
    field_simp
    linarith only [hh]
  have hh := h _ _ ho
  field_simp at hh
  linarith only [hh,ht]

end
end KPZ.Recovery
