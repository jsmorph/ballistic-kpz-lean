module

public import KPZ.Response.AnnulusWalk

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Geometry

open Band

structure Modulus where
  C : ℝ → ℝ
  δ : ℝ → ℝ → ℝ
  large : ∀ ⦃B⦄, 1 ≤ B → B+1 ≤ C B
  positive : ∀ ⦃B ε⦄, 1 ≤ B → 0 < ε → ε ≤ 1 → 0 < δ B ε
  small : ∀ ⦃B ε⦄, 1 ≤ B → 0 < ε → ε ≤ 1 → δ B ε ≤ 1/64

def NearZero (r : ℝ≥0) (B : ℝ) (x : ℤ) := |(x:ℝ)| ≤ B*spatialWidth r

def Boxed (r : ℝ≥0) (B : ℝ) (x : ℤ) (w : List Move) :=
  ∀ ⦃z⦄, visits x w z → NearZero r B z

structure Span (S : Set ℝ) (r : ℝ≥0) (a b : ℝ) : Prop where
  left : a ∈ S
  right : b ∈ S
  low : -4*(r:ℝ) ≤ a
  order : a ≤ b
  high : b ≤ 4*(r:ℝ)

def Connect (y : Input) (r : ℝ≥0) (B : ℝ) (a b : ℝ) (x z : ℤ) (L : ℝ) :=
  ∃ w, Segment (read y a b) x w ∧ endpoint x w = z ∧
    L ≤ earned a b w ∧ Boxed r B x w

/-- Bounds in a bounded window of one assignment at one radius in §28.
The parameters K and τ delimit the range of constants needed in §30. -/
structure Local (S : Set ℝ) (y : Input) (r : ℝ≥0) (K τ : ℝ) (μ : Modulus) : Prop where
  join : ∀ ⦃B⦄, 1 ≤ B → B ≤ K → ∀ ⦃a b⦄, Span S r a b → (r:ℝ)/32 ≤ b-a →
    ∀ ⦃x z⦄, NearZero r B x → NearZero r B z →
    Connect y r (μ.C B) a b x z (-(μ.C B)*beta r)
  perturb : ∀ ⦃B ε⦄, 1 ≤ B → B ≤ K → τ ≤ ε → ε ≤ 1 →
    ∀ ⦃a b a' b'⦄, Span S r a b → Span S r a' b' → (r:ℝ)/32 ≤ b-a → (r:ℝ)/32 ≤ b'-a' →
    |a'-a| ≤ μ.δ B ε*r → |b'-b| ≤ μ.δ B ε*r →
    ∀ ⦃x z x' z'⦄, NearZero r B x → NearZero r B z → NearZero r B x' → NearZero r B z' →
    |(x':ℝ)-x| ≤ μ.δ B ε*spatialWidth r → |(z':ℝ)-z| ≤ μ.δ B ε*spatialWidth r →
    ∀ ⦃w⦄, Segment (read y a b) x w → endpoint x w = z →
    Connect y r (μ.C B) a' b' x' z' (earned a b w - ε*beta r)
  cap : ∀ ⦃B⦄, 1 ≤ B → B ≤ K → ∀ ⦃a b⦄, Span S r a b →
    ∀ ⦃x w⦄, Segment (read y a b) x w →
    NearZero r B x ∨ NearZero r B (endpoint x w) → earned a b w ≤ μ.C B*beta r
  short : ∀ ⦃B ε⦄, 1 ≤ B → B ≤ K → τ ≤ ε → ε ≤ 1 →
    ∀ ⦃a b⦄, Span S r a b → b-a ≤ μ.δ B ε*r →
    ∀ ⦃x w⦄, Segment (read y a b) x w →
    NearZero r B x ∨ NearZero r B (endpoint x w) → earned a b w ≤ ε*beta r
  range : ∀ ⦃B⦄, 1 ≤ B → B ≤ K → ∀ ⦃a b⦄, Span S r a b →
    ∀ ⦃x w⦄, Segment (read y a b) x w →
    NearZero r B x ∨ NearZero r B (endpoint x w) → -B*beta r ≤ earned a b w →
    Boxed r (μ.C B) x w
  motion : ∀ ⦃B ε⦄, 1 ≤ B → B ≤ K → τ ≤ ε → ε ≤ 1 →
    ∀ ⦃a b⦄, Span S r a b → b-a ≤ μ.δ B ε*r →
    ∀ ⦃x w⦄, Segment (read y a b) x w →
    NearZero r B x ∨ NearZero r B (endpoint x w) → -B*beta r ≤ earned a b w →
    |(endpoint x w:ℝ)-x| ≤ ε*spatialWidth r
  loop : ∀ ⦃B ε⦄, 1 ≤ B → B ≤ K → τ ≤ ε → ε ≤ 1 →
    ∀ ⦃a⦄, Span S r (-a) a → τ*r ≤ a → a ≤ μ.δ B ε*r →
    ∀ ⦃x⦄, NearZero r B x → Connect y r (μ.C B) (-a) a x x (-ε*beta r)

variable {r : ℝ≥0} {B D : ℝ} {x : ℤ} {w : List Move}

theorem NearZero.mono (hr : 0 < r) (h : NearZero r B x) (hd : B ≤ D) :
    NearZero r D x := h.trans (mul_le_mul_of_nonneg_right hd (spatialWidth_pos hr).le)

theorem Boxed.start (h : Boxed r B x w) : NearZero r B x := h (visits.start _ _)

theorem Boxed.finish (h : Boxed r B x w) : NearZero r B (endpoint x w) :=
  h (visits.finish _ _)

theorem Boxed.mono (hr : 0 < r) (h : Boxed r B x w) (hd : B ≤ D) :
    Boxed r D x w := fun _ hz => (h hz).mono hr hd

theorem Boxed.append {v : List Move} (h : Boxed r B x w)
    (h' : Boxed r B (endpoint x w) v) : Boxed r B x (w++v) :=
  fun _ hz => hz.append.elim (fun h₁ => h h₁) (fun h₁ => h' h₁)

end Geometry

end Coordinates

end Response

end
end KPZ
