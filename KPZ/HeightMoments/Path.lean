module

public import KPZ.HeightMoments.Append

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Barrier

/-- One entry per mark.  A skipped mark earns zero.  A decision at the
current site earns the reward of the chosen move. -/
inductive Itinerary : History → ℤ → ℤ → List ℕ → Prop
  | nil (x : ℤ) : Itinerary [] x x []
  | skip {x y i : ℤ} {r : History} {p : List ℕ} (h : i ≠ x) (hp : Itinerary r x y p) :
      Itinerary (i::r) x y (0::p)
  | act {x y : ℤ} {r : History} {p : List ℕ} (a : Move) (hp : Itinerary r (a.dest x) y p) :
      Itinerary (x::r) x y (a.reward::p)

variable {x y z : ℤ} {r s : History} {p q : List ℕ} {i j k : ℕ}

theorem Itinerary.length (h : Itinerary r x y p) : p.length = r.length := by
  induction h <;> simp_all

theorem Itinerary.path (h : Itinerary r x y p) :
    ∃ w, Path r x w ∧ endpoint x w = y ∧ score w = p.sum := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl,rfl⟩
  | skip hn _ ih =>
    obtain ⟨w,hp,he,hs⟩ := ih
    exact ⟨w,.skip hn hp,he,by simpa using hs⟩
  | act a _ ih =>
    obtain ⟨w,hp,he,hs⟩ := ih
    exact ⟨a::w,.act a hp,he,by simp [score,hs]⟩

theorem itinerary_of_path {w : List Move} (h : Path r x w) :
    ∃ p, Itinerary r x (endpoint x w) p ∧ p.sum = score w := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl⟩
  | skip hn _ ih =>
    obtain ⟨p,hp,he⟩ := ih
    exact ⟨0::p,.skip hn hp,by simpa using he⟩
  | act a _ ih =>
    obtain ⟨p,hp,he⟩ := ih
    exact ⟨a.reward::p,.act a hp,by simp [score,he]⟩

theorem itinerary_of_leg (h : Leg r x y k) : ∃ p, Itinerary r x y p ∧ k ≤ p.sum := by
  obtain ⟨w,hp,rfl,hs⟩ := h
  obtain ⟨p,he,hk⟩ := itinerary_of_path hp
  exact ⟨p,he,hs.trans_eq hk.symm⟩

theorem Itinerary.append (h : Itinerary r x y p) (h' : Itinerary s y z q) :
    Itinerary (r++s) x z (p++q) := by
  induction h with
  | nil => exact h'
  | skip hn _ ih => exact .skip hn (ih h')
  | act a _ ih => exact .act a (ih h')

theorem Itinerary.split (h : Itinerary (r++s) x z p) :
    ∃ y, Itinerary r x y (p.take r.length) ∧ Itinerary s y z (p.drop r.length) := by
  induction r generalizing x p with
  | nil => exact ⟨x,.nil _,h⟩
  | cons i r ih =>
    cases h with
    | skip hn hp =>
      obtain ⟨y,ha,hb⟩ := ih hp
      exact ⟨y,.skip hn ha,hb⟩
    | act a hp =>
      obtain ⟨y,ha,hb⟩ := ih hp
      exact ⟨y,.act a ha,hb⟩

def earned (p : List ℕ) (k : ℕ) : ℝ := (p.take k).sum

theorem earned_mono (p : List ℕ) : Monotone (earned p) := by
  intro i j hij
  apply Nat.cast_le.mpr
  have h : p.take i ++ (p.drop i).take (j-i) = p.take j := by
    rw [← List.take_add,Nat.add_sub_of_le hij]
  have he := congrArg List.sum h
  rw [List.sum_append] at he
  exact (Nat.le_add_right _ _).trans_eq he

theorem earned_end (h : Itinerary r x y p) : earned p r.length = p.sum := by
  rw [earned,← h.length,List.take_length]

theorem earned_append (h : i ≤ p.length) (q : List ℕ) :
    earned (p++q) i = earned p i := by rw [earned,earned,List.take_append_of_le_length h]

theorem earned_upper (p : List ℕ) (i : ℕ) : earned p i ≤ p.sum := by
  have he := List.take_append_drop i p
  have hh := congrArg List.sum he
  rw [List.sum_append] at hh
  exact Nat.cast_le.mpr ((Nat.le_add_right _ _).trans_eq hh)


theorem Itinerary.portion {u : History} (h : Itinerary (r++s++u) x z p) :
    ∃ y w, Path s y w ∧
      (score w:ℝ) = earned p (r.length+s.length) - earned p r.length := by
  rw [List.append_assoc] at h
  obtain ⟨y,_,hy⟩ := h.split
  obtain ⟨_,hs,_⟩ := hy.split
  obtain ⟨w,hp,_,he⟩ := hs.path
  refine ⟨y,w,hp,?_⟩
  rw [earned,earned,List.take_add,List.sum_append,he,Nat.cast_add,add_sub_cancel_left]

end
end KPZ.HeightMoments
