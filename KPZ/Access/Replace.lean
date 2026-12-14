module

public import KPZ.Access.Bins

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

def Controls (c : Setup) (P N : ℕ) (X : ℤ → ℤ) (ω : Inputs) (F : ℕ → ℝ) :=
  ∀ a b, Panels.Active c P ω X N a → Panels.Active c P ω X N b →
    a.point.height ≤ b.point.height →
    Panels.debit c X ω a - Panels.debit c X ω b ≤ F (Panels.index c b+1) - F (Panels.index c a)

def gain (F : ℕ → ℝ) (T i : ℕ) := F ((i+1)*T+1) - F (i*T)

def attempt (c : Setup) (P T B t R r : ℕ) (u : ℝ) (z : Point) (k : ℤ) :=
  trial c P t R r (k*B) u (start T B z)

def zone (c : Setup) (T B t R : ℕ) (z : Point) :=
  varied c t R (start T B z)

theorem replace (hs : Spacing J P) (hB : 2*J ≤ B) (hm : margin 2 P ≤ B)
    (hT : T = t+16*B) (ht : 4*nodeRadius P < t) (hi : (i+1)*T ≤ N)
    (hX : Panels.steps X) (hF : Monotone F) (hC : Controls c P N X ω F)
    (hl : Through X l.point) (hd : Through X d.point) (hl₀ : 0 ≤ l.point.height)
    (hl' : l.point.height ≤ 2*Panels.layer c (i*T))
    (hd' : 2*Panels.layer c ((i+1)*T) ≤ d.point.height)
    (h₁ : ω ∉ costly c P B H (anchor T B (place c X T B i)))
    (h₂ : ω ∉ costly c P B H (anchor T B (place c X T B (i+1))))
    (hg : gain F T i + 2*H*B + r ≤ u*r)
    (hf : attempt c P T B t R r u (place c X T B i) (offset c X T B i)
      (resample (zone c T B t R (place c X T B i)) ω ξ) ≠ 0) :
    ∃ q w, c.Follows (resample (zone c T B t R (place c X T B i)) ω ξ) l d q w ∧
      q ≤ Panels.debit c X ω d - Panels.debit c X ω l - r := by
  have hb : 0 < B := by unfold margin at hm; omega
  have hn : i*T+4*J < (i+1)*T := by rw [Nat.succ_mul i T]; omega
  obtain ⟨a,b,ha,hb',hat,hab,hbt,hai,hbi,haz,hbz⟩ := contacts hs hB hb hn hi hX c ω
  rw [Nat.cast_mul] at haz hbz
  have hx := to_start hs hm ha.1.1 haz h₁
  have hy := from_end hs hm hb'.1.1 hbz h₂
  have he := arrive hT (place c X T B i) (offset c X T B i)
  rw [next_place] at he
  change c.Linked ω (c.junction P (past (8*B) (anchor T B (place c X T B (i+1)))) ω) _ _ _ at hy
  rw [← he] at hy
  refine splice ht hX hl ha.1.2 hb'.1.2 hd hl₀ (hl'.trans hat) hab (hbt.trans hd') hx hy ?_ hf
  have h := (hC a b ha hb' hab).trans (sub_le_sub (hF (Nat.succ_le_succ hbi)) (hF hai))
  exact (add_le_add_left (add_le_add_left h _) _).trans hg

theorem gain_nonneg (hF : Monotone F) (T i : ℕ) : 0 ≤ gain F T i :=
  sub_nonneg.mpr (hF (by rw [Nat.succ_mul i T]; omega))

theorem gain_sum (hF : Monotone F) (h₀ : F 0 = 0) (hT : 0 < T) (N : ℕ) :
    ∑ i ∈ Finset.range (N/T), gain F T i ≤ 2*F (N+1) := by
  let G (i : ℕ) := F (i*T) + F (i*T+1)
  have h (i : ℕ) : gain F T i ≤ G (i+1) - G i := by
    have hs := hF (show i*T+1 ≤ (i+1)*T by rw [Nat.succ_mul i T]; omega)
    unfold G gain
    linarith
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_range_sub]
  have he := Nat.div_mul_le_self N T
  unfold G
  simp only [zero_mul,zero_add,h₀]
  linarith only [hF (he.trans (Nat.le_succ _)),hF (Nat.succ_le_succ he),hF (Nat.zero_le 1),h₀]

end
end KPZ.Access
