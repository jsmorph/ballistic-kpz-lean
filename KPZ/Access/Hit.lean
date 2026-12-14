module

public import KPZ.Access.Detour

@[expose] public section

namespace KPZ.Access

open MeasureTheory Set Penalty Road Local Junction Filter
open scoped Classical
noncomputable section

variable {c : Setup} {J P B L N : ℕ} {ω : Inputs} {z x y : Point} {H p : ℝ}

open Activation Trials Tests

variable {t R r : ℕ} {j : ℤ} {l a b d : Marked} {ξ : Inputs}
  {u q : ℝ} {w : List Vertex} {X : ℤ → ℤ}

variable {i m n T : ℕ} {k e : ℤ}
variable {F : ℕ → ℝ} {A : ℝ}

variable {S V : Set Point} {η : Inputs} {D : Inputs → ℝ}
variable {E : Ends} {g : ℝ}

def Ends.Spans (E : Ends) (c : Setup) (X : ℤ → ℤ) (T i : ℕ) (ω : Inputs) (s : ℝ) :=
  Through X (E.left ω) ∧ Through X (E.right ω) ∧ 0 ≤ (E.left ω).height ∧
  (E.left ω).height ≤ 2*Panels.layer c (i*T) ∧
  2*Panels.layer c ((i+1)*T) ≤ (E.right ω).height ∧
  Panels.debit c X ω (E.last ω) - Panels.debit c X ω (E.first ω) ≤
    c.balance (E.last ω) ω - c.balance (E.first ω) ω + s

def hit (c : Setup) (P T B t R r : ℕ) (u : ℝ) (G : Inputs → ℝ) (z : Point) (k : ℤ) :=
  opportunity c.Λ (zone c T B t R z) (attempt c P T B t R r u z k) G (threshold r)

theorem hit_unit {G : Inputs → ℝ} (h : UnitTest G)
    (c : Setup) (P T B t R r : ℕ) (u : ℝ) (z : Point) (k : ℤ) :
    UnitTest (hit c P T B t R r u G z k) :=
  unit_opportunity (trial_unit _ _ _ _ _ _ _ _) h _ _ _

def failureAt (c : Setup) (P T B t R r : ℕ) (u H : ℝ) (z : Point) (k : ℤ) :=
  costly c P B H (anchor T B z) ∪ costly c P B H (anchor T B (nextBin z k)) ∪
    unlikely c P t R r (k*B) u (start T B z)

theorem hit_one (hs : Spacing J P) (hB : 2*J ≤ B) (hm : margin 2 P ≤ B)
    (hT : T = t+16*B) (ht : 4*nodeRadius P < t) (hi : (i+1)*T ≤ N)
    (hX : Panels.steps X) (hF : Monotone F) (hC : Controls c P N X ω F)
    (hE : E.Fixed S) (hv : zone c T B t R (place c X T B i) ⊆ S)
    (hb : ∀ a b q w, c.Follows ω a b q w → c.balance b ω - c.balance a ω ≤ q)
    (h₁ : E.Spans c X T i ω g) (hg : g ≤ (r:ℝ)/2)
    (h₂ : E.witness c S r ω = 0) (h₃ : gain F T i + 2*H*B + r ≤ u*r)
    (hf : ω ∉ failureAt c P T B t R r u H (place c X T B i) (offset c X T B i)) :
    hit c P T B t R r u (E.witness c S r) (place c X T B i) (offset c X T B i) ω = 1 := by
  apply opportunity_eq_one h₂ (le_of_not_gt fun h => hf (.inr h))
  intro ξ hξ
  have hl : ω ∉ costly c P B H (anchor T B (place c X T B i)) := fun h => hf (.inl (.inl h))
  have hd : ω ∉ costly c P B H (anchor T B (place c X T B (i+1))) := by
    rw [← next_place]
    exact fun h => hf (.inl (.inr h))
  obtain ⟨hℓ,hᵣ,h₀,h₄,h₅,h₆⟩ := h₁
  obtain ⟨q,w,hq,hq'⟩ := replace (l := E.first ω) (d := E.last ω)
    hs hB hm hT ht hi hX hF hC hℓ hᵣ h₀ h₄ h₅ hl hd h₃ hξ
  exact hE.win hv hb ⟨q,w,hq,by linarith only [hq',hg,h₆]⟩


theorem slow_payment (hs : Spacing J P) (hB : 2*J ≤ B) (hm : margin 2 P ≤ B)
    (hT : T = t+16*B) (ht : 4*nodeRadius P < t) (hi : (i+1)*T ≤ N)
    (hX : Panels.steps X) (hF : Monotone F) (hC : Controls c P N X ω F)
    (hE : E.Fixed S) (hv : zone c T B t R (place c X T B i) ⊆ S)
    (hb : ∀ a b q w, c.Follows ω a b q w → c.balance b ω - c.balance a ω ≤ q)
    (h₁ : E.Spans c X T i ω g) (hg : 0 ≤ g) (hr : 0 < r) (hA : 0 < A)
    (hu : A*T + 2*H*B + r ≤ u*r) :
    1 ≤ ind (failureAt c P T B t R r u H (place c X T B i) (offset c X T B i)) ω +
      gain F T i / (A*T) + (E.witness c S r ω + 2*g/r) +
      hit c P T B t R r u (E.witness c S r) (place c X T B i) (offset c X T B i) ω := by
  have h₀ := gain_nonneg hF T i
  have h₂ := ((E.unit c S r).bounds ω).1
  have h₃ := ((hit_unit (E.unit c S r) c P T B t R r u (place c X T B i)
    (offset c X T B i)).bounds ω).1
  have hp : 0 < T := by omega
  have h₄ : 0 ≤ gain F T i / (A*T) := by positivity
  have h₅ : 0 ≤ 2*g/r := by positivity
  rw [ind_eq]
  split
  · linarith only [h₂,h₃,h₄,h₅]
  rename_i hf
  by_cases hv' : gain F T i ≤ A*T
  · by_cases hw : g ≤ (r:ℝ)/2
    · by_cases h : E.witness c S r ω = 0
      · rw [hit_one hs hB hm hT ht hi hX hF hC hE hv hb h₁ hw h (by linarith only [hv',hu]) hf]
        linarith only [h₂,h₄,h₅]
      have he : E.witness c S r ω = 1 := by
        simp only [Ends.witness,ind_eq] at h ⊢
        split at h
        · rename_i hw'; simp [hw']
        exact (h rfl).elim
      linarith only [he,h₃,h₄,h₅]
    have hw' : 1 ≤ 2*g/r := (one_le_div (by positivity)).mpr (by linarith only [hw])
    linarith only [h₂,h₃,h₄,hw']
  have hv'' := (one_le_div (by positivity : 0 < A*T)).mpr (le_of_not_ge hv')
  linarith only [hv'',h₂,h₃,h₅]

end
end KPZ.Access
