module

public import KPZ.Penalty.Maxima

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

abbrev Environment := ℤ → Layer

def window (z : Environment) (j : ℤ) (n : ℕ) : Block n :=
  fun i => z (j+i.val)

def extend {n : ℕ} (z : Block n) : Environment :=
  fun j => if h : j.toNat < n then z ⟨j.toNat,h⟩ else fun _ => false

theorem window_extend {n : ℕ} (z : Block n) : window (extend z) 0 n = z := by
  funext i
  simp [window,extend]

theorem window_tail (z : Environment) (j : ℤ) (n : ℕ) :
    Fin.tail (window z j (n+1)) = window z (j+1) n := by
  funext i
  change z (j+i.succ.val) = z (j+1+i.val)
  congr 1
  simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
  omega

/-- The crossing above sites `x` and `x+1` in layer `j` is `mid j x`. -/
inductive Vertex where
  | site (j x : ℤ)
  | mid (j x : ℤ)
  deriving DecidableEq

open Vertex

def Vertex.height : Vertex → ℤ
  | .site j _ => 2*j
  | .mid j _ => 2*j+1

def Vertex.position : Vertex → ℤ
  | .site _ x => 2*x
  | .mid _ x => 2*x+1

theorem Vertex.coords_injective : Function.Injective (fun a : Vertex => (a.height,a.position)) := by
  intro a b
  cases a <;> cases b <;> simp only [Prod.mk.injEq,Vertex.height,Vertex.position,
    site.injEq,mid.injEq] <;> intro h <;> omega

instance : Countable Vertex := Vertex.coords_injective.countable

inductive Arc (Λ : ℕ) (z : Environment) : Vertex → Vertex → ℝ → Prop where
  | stay (j x : ℤ) : Arc Λ z (.site j x) (.site (j+1) x) (pay Λ (z j) x .stay)
  | enter (j x k : ℤ) (hx : x = k ∨ x = k+1) :
      Arc Λ z (.site j x) (.mid j k) (pay Λ (z j) x .right)
  | leave (j k y : ℤ) (hy : y = k ∨ y = k+1) :
      Arc Λ z (.mid j k) (.site (j+1) y) 0

/-- The list records vertices after the start, including the endpoint. -/
inductive Walk (Λ : ℕ) (z : Environment) : Vertex → Vertex → ℝ → List Vertex → Prop where
  | nil (a : Vertex) : Walk Λ z a a 0 []
  | cons {a b c : Vertex} {r s : ℝ} {p : List Vertex}
      (edge : Arc Λ z a b r) (tail : Walk Λ z b c s p) : Walk Λ z a c (r+s) (b::p)

variable {Λ : ℕ} {z z' : Environment} {a b c d : Vertex} {r s : ℝ} {p q : List Vertex}

theorem Arc.increasing (e : Arc Λ z a b r) : a.height < b.height := by
  cases e <;> simp only [Vertex.height] <;> omega

theorem Arc.displacement (e : Arc Λ z a b r) : |b.position-a.position| ≤ b.height-a.height := by
  cases e <;> simp only [Vertex.position,Vertex.height,abs_le] <;> omega

theorem Arc.mono (e : Arc Λ z a b r) (h : z ≤ z') : ∃ s, r ≤ s ∧ Arc Λ z' a b s := by
  cases e with
  | stay j x => exact ⟨_,pay_mono (h j) _ _ _,.stay j x⟩
  | enter j x k hx => exact ⟨_,pay_mono (h j) _ _ _,.enter j x k hx⟩
  | leave j k y hy => exact ⟨_,le_rfl,.leave j k y hy⟩

theorem Walk.mono (w : Walk Λ z a b r p) (h : z ≤ z') : ∃ s, r ≤ s ∧ Walk Λ z' a b s p := by
  induction w with
  | nil a => exact ⟨_,le_rfl,.nil _⟩
  | cons e _ ih =>
    obtain ⟨_,he,e'⟩ := e.mono h
    obtain ⟨_,ht,t'⟩ := ih
    exact ⟨_,add_le_add he ht,.cons e' t'⟩

theorem Walk.displacement (w : Walk Λ z a b r p) : |b.position-a.position| ≤ b.height-a.height := by
  induction w with
  | nil a => simp
  | cons e _ ih => have := e.displacement; rw [abs_le] at *; omega

theorem Walk.time (w : Walk Λ z a b r p) : a.height ≤ b.height :=
  sub_nonneg.mp ((abs_nonneg _).trans w.displacement)

theorem Walk.same_time (w : Walk Λ z a b r p) (h : a.height = b.height) :
    a = b ∧ r = 0 ∧ p = [] := by
  cases w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons e w => exact False.elim ((e.increasing.trans_le w.time).ne h)

theorem Walk.append (w : Walk Λ z a b r p) (w' : Walk Λ z b c s q) :
    Walk Λ z a c (r+s) (p++q) := by
  induction w with
  | nil => simpa using w'
  | cons e _ ih =>
    rw [add_assoc,List.cons_append]
    exact .cons e (ih w')

theorem Walk.split (w : Walk Λ z a b r p) (h : c ∈ a::p) :
    ∃ (u v : List Vertex) (t t' : ℝ),
      p = u++v ∧ r = t+t' ∧ Walk Λ z a c t u ∧ Walk Λ z c b t' v := by
  induction w with
  | nil a =>
    simp only [List.mem_singleton] at h
    subst c
    exact ⟨[],[],0,0,rfl,(zero_add _).symm,.nil _,.nil _⟩
  | @cons a d b r s p e w ih =>
    rcases List.mem_cons.mp h with rfl|hc
    · exact ⟨[],d::p,0,_,rfl,(zero_add _).symm,.nil _,.cons e w⟩
    obtain ⟨u,v,t,t',rfl,rfl,w₁,w₂⟩ := ih hc
    exact ⟨d::u,v,_,_,rfl,(add_assoc _ _ _).symm,.cons e w₁,w₂⟩

theorem Walk.exchange (w : Walk Λ z a b r p) (w' : Walk Λ z c d s q)
    {e : Vertex} (hp : e ∈ a::p) (hq : e ∈ c::q) :
    ∃ u v : List Vertex, ∃ t t' : ℝ, r+s = t+t' ∧ Walk Λ z a d t u ∧ Walk Λ z c b t' v := by
  obtain ⟨_,_,_,_,_,hr,w₁,w₂⟩ := w.split hp
  obtain ⟨_,_,_,_,_,hs,w₃,w₄⟩ := w'.split hq
  exact ⟨_,_,_,_,by rw [hr,hs]; ring,w₁.append w₄,w₃.append w₂⟩

inductive Step (Λ : ℕ) (z : Environment) (j : ℤ) : ℤ → ℤ → ℝ → List Vertex → Prop where
  | stay (x : ℤ) : Step Λ z j x x (pay Λ (z j) x .stay) []
  | cross (x k y : ℤ) (hx : x = k ∨ x = k+1) (hy : y = k ∨ y = k+1) :
      Step Λ z j x y (pay Λ (z j) x .right) [.mid j k]

variable {j k x y : ℤ}

theorem Step.prepend (h : Step Λ z j x y r p) (w : Walk Λ z (.site (j+1) y) b s q) :
    Walk Λ z (.site j x) b (r+s) (p++site (j+1) y::q) := by
  cases h with
  | stay => exact .cons (.stay _ _) w
  | cross =>
    rename_i k hx hy
    simpa using Walk.cons (.enter j x k hx) (.cons (.leave j k y hy) w)

theorem Walk.head (w : Walk Λ z (.site j x) (.site k y) r p) (h : j ≠ k) :
    ∃ (u : ℤ) (q q' : List Vertex) (s t : ℝ), p = q++site (j+1) u::q' ∧
      r = s+t ∧ Step Λ z j x u s q ∧ Walk Λ z (.site (j+1) u) (.site k y) t q' := by
  cases w with
  | nil => exact (h rfl).elim
  | cons e w =>
    cases e with
    | stay => exact ⟨_,[],_,_,_,rfl,rfl,.stay _,w⟩
    | enter _ _ i hx =>
      cases w with
      | cons e' w' =>
        cases e' with
        | leave _ _ u hu => exact ⟨u,[.mid j i],_,_,_,rfl,by rw [zero_add],.cross _ _ _ hx hu,w'⟩

theorem Step.dominated (h : Step Λ z j x y r p) :
    ∃ a : Move, a.dest x = y ∧ r ≤ pay Λ (z j) x a := by
  cases h with
  | stay => exact ⟨.stay,rfl,le_rfl⟩
  | cross =>
    rename_i k hx hy
    rcases lt_trichotomy x y with hxy|hxy|hxy
    · exact ⟨.right,by simp [Move.dest]; omega,le_rfl⟩
    · refine ⟨.stay,hxy,le_trans ?_ (pay_stay _ _ _)⟩
      cases hb : z j x <;> simp [pay,hb,Move.reward]
    · exact ⟨.left,by simp [Move.dest]; omega,le_rfl⟩

theorem move_step (Λ : ℕ) (z : Environment) (j x : ℤ) (a : Move) :
    ∃ p, Step Λ z j x (a.dest x) (pay Λ (z j) x a) p := by
  cases a with
  | stay => exact ⟨_,.stay _⟩
  | right => exact ⟨_,.cross _ x _ (.inl rfl) (.inr rfl)⟩
  | left => exact ⟨_,.cross _ (x-1) _ (.inr (by omega)) (.inl rfl)⟩

end
end KPZ.Penalty
