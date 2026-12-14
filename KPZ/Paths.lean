module

public import Std

@[expose] public section

namespace KPZ

inductive Move where
  | stay
  | left
  | right
  deriving DecidableEq, Repr

def Move.dest (x : Int) : Move → Int
  | .stay => x
  | .left => x - 1
  | .right => x + 1

def Move.reward : Move → Nat
  | .stay => 1
  | .left | .right => 0

def score : List Move → Nat
  | [] => 0
  | a :: w => a.reward + score w

def endpoint (x : Int) : List Move → Int
  | [] => x
  | a :: w => endpoint (a.dest x) w

theorem score_append (p q : List Move) : score (p ++ q) = score p + score q := by
  induction p with
  | nil => simp [score]
  | cons a p ih => simp [score, ih, Nat.add_assoc]

theorem decision_bound (x : Int) (w : List Move) :
    (endpoint x w - x).natAbs + score w ≤ w.length := by
  induction w generalizing x with
  | nil => simp [endpoint, score]
  | cons a w ih =>
    specialize ih (a.dest x)
    cases a <;> simp only [endpoint, score, Move.dest, Move.reward, List.length_cons] at * <;> omega

inductive Path : List Int → Int → List Move → Prop where
  | nil (x : Int) : Path [] x []
  | skip {i x : Int} {r : List Int} {w : List Move} :
      i ≠ x → Path r x w → Path (i :: r) x w
  | act {x : Int} {r : List Int} {w : List Move} (a : Move) :
      Path r (a.dest x) w → Path (x :: r) x (a :: w)

variable {r s : List Int} {x y : Int} {w : List Move}

theorem Path.length_le (h : Path r x w) : w.length ≤ r.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | skip _ _ ih => exact Nat.le_succ_of_le ih
  | act _ _ ih => exact Nat.succ_le_succ ih

theorem Path.append {q : List Move} (hw : Path r x w) (hq : Path s (endpoint x w) q) :
    Path (r ++ s) x (w ++ q) := by
  induction hw with
  | nil => exact hq
  | skip ne _ ih => exact .skip ne (ih hq)
  | act a _ ih => exact .act a (ih hq)

theorem Path.split (h : Path (r ++ s) x w) :
    ∃ p q, w = p ++ q ∧ Path r x p ∧ Path s (endpoint x p) q := by
  induction r generalizing x w with
  | nil => exact ⟨[], w, rfl, .nil _, h⟩
  | cons i r ih =>
    cases h with
    | skip ne hp =>
      obtain ⟨p,q,rfl,hr,hs⟩ := ih hp
      exact ⟨p,q,rfl,.skip ne hr,hs⟩
    | act a hp =>
      obtain ⟨p,q,rfl,hr,hs⟩ := ih hp
      exact ⟨a :: p,q,rfl,.act a hr,hs⟩

theorem Path.insert (h : Path r x w) (sub : r.Sublist s) :
    ∃ q, Path s x q ∧ endpoint x q = endpoint x w ∧ score w ≤ score q ∧ w.length ≤ q.length := by
  induction sub generalizing x w with
  | slnil => exact ⟨_,h,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons i sub ih =>
    obtain ⟨q,hq,eq,le,len⟩ := ih h
    by_cases e : i = x
    · subst i
      exact ⟨.stay :: q,.act .stay hq,eq,by simp [score, Move.reward]; omega,
        Nat.le_succ_of_le len⟩
    · exact ⟨_,.skip e hq,eq,le,len⟩
  | cons_cons i sub ih =>
    cases h with
    | skip ne hp =>
      obtain ⟨q,hq,eq,le,len⟩ := ih hp
      exact ⟨_,.skip ne hq,eq,le,len⟩
    | act a hp =>
      obtain ⟨q,hq,eq,le,len⟩ := ih hp
      exact ⟨a :: q,.act a hq,eq,Nat.add_le_add_left le _,Nat.succ_le_succ len⟩

end KPZ
