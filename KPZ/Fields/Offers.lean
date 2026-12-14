module

public import KPZ.Fields.Planar

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def Offers (H₀ H₁ : ℤ → ℝ) (ω : Slice) (c : ℝ) : Prop :=
  ∀ x y : ℤ, ∀ k : ℕ, passageScore x y ω = ↑k → H₀ y + k - c ≤ H₁ x

def IsOffer (H₀ H₁ : ℤ → ℝ) (ω : Slice) (c : ℝ) (x y : ℤ) : Prop :=
  ∃ k : ℕ, passageScore x y ω = ↑k ∧ H₁ x = H₀ y + k - c

variable {H₀ H₁ : ℤ → ℝ} {ω : Slice} {c : ℝ} {a b i j x : ℤ}

theorem Offers.exchange (h : Offers H₀ H₁ ω c) (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x)
    (hab : a ≤ b) (hij : i ≤ j)
    (hl : IsOffer H₀ H₁ ω c a j) (hr : IsOffer H₀ H₁ ω c b i) :
    IsOffer H₀ H₁ ω c a i ∧ IsOffer H₀ H₁ ω c b j := by
  obtain ⟨k,hk,he⟩ := hl
  obtain ⟨l,hl,hf⟩ := hr
  obtain ⟨m,n,hm,hn,hh⟩ := passage_exchange hc hd hab hij hk hl
  have h₁ := h a i m hm
  have h₂ := h b j n hn
  have h₃ : (k:ℝ)+l ≤ m+(n:ℝ) := by exact_mod_cast hh
  exact ⟨⟨m,hm,by linarith⟩,⟨n,hn,by linarith⟩⟩

theorem Offers.interval (h : Offers H₀ H₁ ω c) (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x)
    (hx : a ≤ x) (hx' : x ≤ b)
    (hl : IsOffer H₀ H₁ ω c a i) (hr : IsOffer H₀ H₁ ω c b j)
    (ho : ∃ y, IsOffer H₀ H₁ ω c x y) :
    ∃ y, min i j ≤ y ∧ y ≤ max i j ∧ IsOffer H₀ H₁ ω c x y := by
  obtain ⟨y,hy⟩ := ho
  rcases le_or_gt i y with hi|hi
  · rcases le_or_gt y j with hj|hj
    · exact ⟨y,(min_le_left _ _).trans hi,hj.trans (le_max_right _ _),hy⟩
    · exact ⟨j,min_le_right _ _,le_max_right _ _,(h.exchange hc hd hx' hj.le hy hr).1⟩
  · exact ⟨i,min_le_left _ _,le_max_left _ _,(h.exchange hc hd hx hi.le hl hy).2⟩

end
end KPZ.Fields
