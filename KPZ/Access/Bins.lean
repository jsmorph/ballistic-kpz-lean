module

public import KPZ.Access.Outside
public import KPZ.Panels.Control
public import KPZ.Trace.Intervals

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

def bin (c : Setup) (X : ℤ → ℤ) (B n : ℕ) := Panels.atRow c X n / (B:ℤ)

def anchor (T B : ℕ) (z : Point) : Point := (z.1*T,z.2*B)

def start (T B : ℕ) (z : Point) := future (8*B) (anchor T B z)

def nextBin (z : Point) (k : ℤ) := z+(1,k)

def place (c : Setup) (X : ℤ → ℤ) (T B i : ℕ) : Point := (i,bin c X B (i*T))

def offset (c : Setup) (X : ℤ → ℤ) (T B i : ℕ) :=
  bin c X B ((i+1)*T) - bin c X B (i*T)

theorem next_place (c : Setup) (X : ℤ → ℤ) (T B i : ℕ) :
    nextBin (place c X T B i) (offset c X T B i) = place c X T B (i+1) := by
  ext <;> simp [nextBin,place,offset]

theorem anchor_place (c : Setup) (X : ℤ → ℤ) (T B i : ℕ) :
    anchor T B (place c X T B i) = ((i:ℤ)*T,bin c X B (i*T)*B) := rfl

theorem arrive (hT : T = t+16*B) (z : Point) (k : ℤ) :
    finish t (k*B)+start T B z = past (8*B) (anchor T B (nextBin z k)) := by
  ext <;> simp [start,future,anchor,past,nextBin,finish,hT] <;> ring

theorem rounding (hB : 0 < B) (c : Setup) (X : ℤ → ℤ) (n : ℕ) :
    0 ≤ Panels.atRow c X n - bin c X B n * B ∧
      Panels.atRow c X n - bin c X B n * B < B := by
  have hb : 0 < (B:ℤ) := by exact_mod_cast hB
  rw [bin,mul_comm,← Int.emod_def]
  exact ⟨Int.emod_nonneg _ hb.ne',Int.emod_lt_of_pos _ hb⟩

theorem nearby (hB : 2*J ≤ B) (hb : 0 < B)
    (ht : |c.row a.point-(n:ℤ)| ≤ 2*(J:ℤ))
    (hx : |c.column a.point-Panels.atRow c X n| ≤ 2*(J:ℤ)) :
    Lattice.distance ((n:ℤ),bin c X B n*B) (c.tile a.point) ≤ 2*B := by
  have := rounding hb c X n
  simp only [distance_bounds,Setup.tile,abs_le,Nat.cast_mul,Nat.cast_ofNat] at ht hx ⊢
  omega

theorem contacts (hs : Spacing J P) (hB : 2*J ≤ B) (hb : 0 < B)
    (hn : n+4*J < m) (hm : m ≤ N) (hX : Panels.steps X) (c : Setup) (ω : Inputs) :
    ∃ a b, Panels.Active c P ω X N a ∧ Panels.Active c P ω X N b ∧
      2*Panels.layer c n ≤ a.point.height ∧ a.point.height ≤ b.point.height ∧
      b.point.height ≤ 2*Panels.layer c m ∧ n ≤ Panels.index c a ∧ Panels.index c b ≤ m ∧
      Lattice.distance ((n:ℤ),bin c X B n*B) (c.tile a.point) ≤ 2*B ∧
      Lattice.distance ((m:ℤ),bin c X B m*B) (c.tile b.point) ≤ 2*B := by
  obtain ⟨a,ha,h₁,h₂,h₃⟩ := Panels.future hs ω hX c (Panels.layer c n)
  obtain ⟨b,hb',h₄,h₅,h₆⟩ := Panels.past hs ω hX c (Panels.layer c m)
  rw [Panels.moment_layer] at h₂ h₅
  have h₇ : (n:ℤ) ≤ c.row a.point :=
    (Panels.moment_layer c n).symm.trans_le (c.row_mono h₁)
  have h₈ : c.row b.point ≤ (m:ℤ) :=
    (c.row_mono (v := .site (Panels.layer c m) 0) h₄).trans_eq (Panels.moment_layer c m)
  have h₉ : a.point.height ≤ b.point.height := (c.height_lt (by omega)).le
  have h₀ : 0 ≤ a.point.height := Panels.height_start (c := c) (by omega)
  have hh := (Panels.layer_mono c).monotone hm
  refine ⟨a,b,⟨ha,h₀,by omega⟩,⟨hb',by omega,by omega⟩,h₁,h₉,h₄,?_,?_,
    nearby hB hb ?_ h₃,nearby hB hb ?_ h₆⟩
  all_goals simp only [Panels.index,abs_le]; omega

end
end KPZ.Access
