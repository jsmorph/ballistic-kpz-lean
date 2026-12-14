module

public import KPZ.Fields.Offers
public import KPZ.Fields.Point

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Fields

def InEnvelope (H₀ H₁ : ℤ → ℝ) (ω : Slice) (c : ℝ) (L R i : ℤ) : Prop :=
  ∃ x, L ≤ x ∧ x ≤ R ∧ IsOffer H₀ H₁ ω c i x

variable {F G H J : ℤ → ℝ} {ω : Slice} {c : ℝ} {i j L R a b : ℤ}

theorem inEnvelope_between (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x)
    (h : Offers F H ω c) (hi : a ≤ i) (hi' : i ≤ b)
    (ha : InEnvelope F H ω c L R a) (hb : InEnvelope F H ω c L R b)
    (he : ∃ x, IsOffer F H ω c i x) : InEnvelope F H ω c L R i := by
  obtain ⟨x,hx,hx',hx₁⟩ := ha
  obtain ⟨y,hy,hy',hy₁⟩ := hb
  obtain ⟨z,hz,hz',hz₁⟩ := h.interval hc hd hi hi' hx₁ hy₁ he
  exact ⟨z,(le_min hx hy).trans hz,hz'.trans (max_le hx' hy'),hz₁⟩

theorem gradient_squeeze (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x)
    (h : Offers F H ω c) (hai : a ≤ i) (hij : i ≤ j) (hjb : j ≤ b)
    (hr : passageScore a R ω ≠ ⊥) (hl : passageScore b L ω ≠ ⊥)
    (hi : InEnvelope F H ω c L R i) (hj : InEnvelope F H ω c L R j) :
    score0 j L ω - score0 i L ω ≤ H j - H i ∧
      H j - H i ≤ score0 j R ω - score0 i R ω := by
  obtain ⟨x,hx,hx',k,hk,hi⟩ := hi
  obtain ⟨y,hy,hy',m,hm,hj⟩ := hj
  obtain ⟨r,hr'⟩ := WithBot.ne_bot_iff_exists.mp hr
  obtain ⟨l,hl'⟩ := WithBot.ne_bot_iff_exists.mp hl
  obtain ⟨_,s,_,hs,_⟩ := passage_exchange hc hd hai hx' hr'.symm hk
  obtain ⟨t,_,ht,_,_⟩ := passage_exchange hc hd hjb hy hm hl'.symm
  constructor
  · obtain ⟨u,v,hu,hv,he⟩ := passage_exchange hc hd hij hx hk ht
    rw [score0_eq ht,score0_eq hu]
    linarith only [hi,h j x v hv,show (k:ℝ)+t ≤ u+(v:ℝ) by exact_mod_cast he]
  · obtain ⟨u,v,hu,hv,he⟩ := passage_exchange hc hd hij hy' hs hm
    rw [score0_eq hv,score0_eq hs]
    linarith only [hj,h i y u hu,show (s:ℝ)+m ≤ u+(v:ℝ) by exact_mod_cast he]

def variation (H J : ℤ → ℝ) (ℓ : ℕ) :=
  ∑ i ∈ Finset.range ℓ, |(H (i+1) - H i) - (J (i+1) - J i)|

theorem variation_le (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x)
    (h : Offers F H ω c) (g : Offers G J ω c) {ℓ : ℕ}
    (hr : passageScore 0 R ω ≠ ⊥) (hl : passageScore ℓ L ω ≠ ⊥)
    (hH : ∀ i : ℤ, 0 ≤ i → i ≤ ℓ → InEnvelope F H ω c L R i)
    (hJ : ∀ i : ℤ, 0 ≤ i → i ≤ ℓ → InEnvelope G J ω c L R i) :
    variation H J ℓ ≤ score0 ℓ R ω - score0 ℓ L ω - (score0 0 R ω - score0 0 L ω) := by
  let f := fun i : ℕ => score0 i R ω - score0 i L ω
  change _ ≤ f ℓ - f 0
  rw [← Finset.sum_range_sub f]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  have he (F H : ℤ → ℝ) (h : Offers F H ω c)
      (hH : ∀ i : ℤ, 0 ≤ i → i ≤ ℓ → InEnvelope F H ω c L R i) :=
    gradient_squeeze hc hd h (show (0:ℤ) ≤ i by omega)
      (show (i:ℤ) ≤ i+1 by omega) (by omega) hr hl
      (hH _ (by omega) (by omega)) (hH _ (by omega) (by omega))
  obtain ⟨h₀,h₁⟩ := he _ _ h hH
  obtain ⟨h₂,h₃⟩ := he _ _ g hJ
  simp only [f,Nat.cast_add,Nat.cast_one]
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

end Response

end
end KPZ
