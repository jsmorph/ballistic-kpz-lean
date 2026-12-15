module

public import KPZ.Response.Avoidance
public import KPZ.Response.ExposurePanels

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Harris
open scoped ENNReal

namespace Exposure

abbrev Itinerary (n : ℕ) := Fin n → List Move
abbrev Sequence (n : ℕ) := Fin n → History

variable {n : ℕ} {x : ℤ}

def joined {α : Type*} (r : Fin n → List α) : List α := (List.ofFn r).flatten

def site (x : ℤ) (w : Itinerary n) (i : Fin n) : ℤ :=
  endpoint x ((List.ofFn w).take i.val).flatten

def Follows (x : ℤ) (w : Itinerary n) (r : Sequence n) : Prop :=
  ∀ i, Path (r i) (site x w i) (w i)

@[simp] theorem joined_zero {α : Type*} (r : Fin 0 → List α) : joined r = [] := by
  simp [joined]

theorem joined_succ {α : Type*} (r : Fin (n+1) → List α) :
    joined r = r 0 ++ joined (Fin.tail r) := by
  rw [joined,List.ofFn_succ,List.flatten_cons]
  rfl

@[simp] theorem site_zero (x : ℤ) (w : Itinerary (n+1)) : site x w 0 = x := rfl

theorem site_succ (x : ℤ) (w : Itinerary (n+1)) (i : Fin n) :
    site x w i.succ = site (endpoint x (w 0)) (Fin.tail w) i := by
  rw [site,List.ofFn_succ,Fin.val_succ,List.take_succ_cons,List.flatten_cons,endpoint_append]
  rfl

theorem follows_succ {w : Itinerary (n+1)} {r : Sequence (n+1)} :
    Follows x w r ↔ Path (r 0) x (w 0) ∧
      Follows (endpoint x (w 0)) (Fin.tail w) (Fin.tail r) := by
  constructor
  · intro h
    exact ⟨h 0,fun i => by simpa only [site_zero,site_succ,Fin.tail] using h i.succ⟩
  · rintro ⟨h,g⟩ i
    cases i using Fin.cases with
    | zero => exact h
    | succ i => rw [site_succ]; exact g i

theorem path_follows {r : Sequence n} {a : List Move} (h : Path (joined r) x a) :
    ∃ w, Follows x w r ∧ joined w = a := by
  induction n generalizing x a with
  | zero =>
    rw [joined_zero] at h
    cases h
    exact ⟨Fin.elim0,fun i => i.elim0,joined_zero _⟩
  | succ n ih =>
    rw [joined_succ] at h
    obtain ⟨a,b,rfl,ha,hb⟩ := h.split
    obtain ⟨w,hw,rfl⟩ := ih hb
    refine ⟨Fin.cons a w,follows_succ.mpr ?_,?_⟩
    · simpa using And.intro ha hw
    · rw [joined_succ]
      simp

theorem matching_prefix {r : History} {a b c d : List Move}
    (ha : Path r x a) (hb : Path r x b) (h : a ++ c = b ++ d) : a = b ∧ c = d := by
  induction ha generalizing b with
  | nil => cases hb; exact ⟨rfl,h⟩
  | skip hi _ ih =>
    cases hb with
    | skip _ hb => exact ih hb h
    | act => exact (hi rfl).elim
  | act a _ ih =>
    cases hb with
    | skip hi _ => exact (hi rfl).elim
    | act b hb =>
      obtain ⟨rfl,h'⟩ := List.cons.inj h
      obtain ⟨rfl,rfl⟩ := ih hb h'
      exact ⟨rfl,rfl⟩

variable {w u : Itinerary n} {r s : Sequence n}

theorem Follows.path (h : Follows x w r) : Path (joined r) x (joined w) := by
  induction n generalizing x with
  | zero => rw [joined_zero,joined_zero]; exact .nil _
  | succ n ih =>
    rw [joined_succ,joined_succ]
    obtain ⟨h₀,h₁⟩ := follows_succ.mp h
    exact h₀.append (ih h₁)

theorem Follows.unique (h : Follows x w r) (g : Follows x u r) (he : joined w = joined u) :
    w = u := by
  induction n generalizing x with
  | zero => exact Subsingleton.elim ..
  | succ n ih =>
    rw [joined_succ,joined_succ] at he
    obtain ⟨h₀,h₁⟩ := follows_succ.mp h
    obtain ⟨g₀,g₁⟩ := follows_succ.mp g
    obtain ⟨h₂,h₃⟩ := matching_prefix h₀ g₀ he
    rw [h₂] at h₁
    have hh := ih h₁ g₁ h₃
    rw [← Fin.cons_self_tail w,h₂,hh,Fin.cons_self_tail]

theorem Retained.append {a b : List Move} {p q r s : History}
    (h : Retained x a p q) (g : Retained (endpoint x a) b r s) :
    Retained x (a ++ b) (p ++ r) (q ++ s) := by
  induction h with
  | nil => exact g
  | skip hi _ ih => exact .skip hi (ih g)
  | omitRing hi _ ih => exact .omitRing hi (ih g)
  | act a _ ih => exact .act a (ih g)

theorem retained_joined (h : ∀ i, Retained (site x w i) (w i) (r i) (s i)) :
    Retained x (joined w) (joined r) (joined s) := by
  induction n generalizing x with
  | zero => simp only [joined_zero]; exact .nil _
  | succ n ih =>
    rw [joined_succ,joined_succ r,joined_succ s]
    apply Retained.append (h 0)
    apply ih
    intro i
    simpa only [site_zero,site_succ,Fin.tail] using h i.succ

end Exposure

end Response

end
end KPZ
