module

public import KPZ.ObservedPaths.Left
public import KPZ.Response.CylinderCandidates

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

variable {J : Prices} {W U : Itinerary n} {R V : Sequence n}

def Chosen (J : Prices) (x : ℤ) (W : Itinerary n) (R : Sequence n) :=
  Follows x W R ∧ Winner J x (joined W) (joined R)

theorem chosen_exists (J : Prices) (R : Sequence n) : ∃ x W, Chosen J x W R := by
  obtain ⟨x,w,hw⟩ := winner_exists J (joined R)
  obtain ⟨W,hW,rfl⟩ := path_follows hw.2.1
  exact ⟨x,W,hW,hw⟩

theorem Chosen.unique (h : Chosen J x W R) (g : Chosen J y U R) :
    x = y ∧ W = U := by
  obtain ⟨rfl,he⟩ := h.2.unique g.2
  exact ⟨rfl,h.1.unique g.1 he⟩

theorem Chosen.delete (h : Chosen J x W V)
    (g : ∀ i, Retained (site x W i) (W i) (R i) (V i)) :
    Chosen J x W R :=
  ⟨fun i => (g i).paths.1,h.2.delete (retained_joined g)⟩

theorem recorded (J : Prices) (x : ℤ) (W : Itinerary n) :
    Recorded (site x W) W ({R | Chosen J x W R}.indicator 1) := by
  intro R i
  constructor
  · exact fun _ => Set.indicator_le (g := 1) (fun _ _ => le_rfl) _
  · intro p hp
    by_cases he : Chosen J x W (Function.update R i p)
    · simpa only [Function.update_self] using he.1 i
    · simp [he] at hp
  · intro p q hpq
    by_cases hq : Chosen J x W (Function.update R i q)
    · have hp : Chosen J x W (Function.update R i p) := by
        apply hq.delete
        intro j
        by_cases hj : j = i
        · subst j
          simpa using hpq
        simpa [Function.update_of_ne hj] using Retained.refl (hq.1 j)
      simp [hp,hq]
    simp [hq]

def positions (x : ℤ) (W : Itinerary n) (i : Fin (n+1)) := endpoint x (initial W i)

def Request (B : Box) (P : (Fin (n+1) → ℤ) → ℕ → Prop)
    (x : ℤ) (W : Itinerary n) :=
  inside B x (joined W) ∧ P (positions x W) (score (joined W))

def Possible (B : Box) (P : (Fin (n+1) → ℤ) → ℕ → Prop) (R : Sequence n) :=
  ∃ y U, Follows y U R ∧ Request B P y U

def Avoids (B : Box) (P : (Fin (n+1) → ℤ) → ℕ → Prop)
    (x : ℤ) (W : Itinerary n) (R : Sequence n) :=
  ∃ y U, Follows y U R ∧ Request B P y U ∧
    ¬Meets x (joined W) y (joined U) (joined R)

theorem initial_last {α : Type*} (W : Fin n → List α) :
    Meeting.initial W (Fin.last n) = joined W := by
  rw [Meeting.initial,Fin.val_last,List.take_of_length_le (by simp)]
  rfl

theorem grows (B : Box) {P : (Fin (n+1) → ℤ) → ℕ → Prop} (hP : ∀ z, Monotone (P z)) :
    Growing ({R | Possible B P R}.indicator (1 : Sequence n → ℝ≥0∞)) := by
  intro R V h
  by_cases he : Possible B P R
  · have hv : Possible B P V := by
      obtain ⟨x,W,hw,hi,hp⟩ := he
      obtain ⟨U,hu,he,hl⟩ := Coordinates.Cylinder.lift_itinerary hw h
      have h₀ : positions x U = positions x W := by
        ext i
        cases i using Fin.lastCases with
        | cast i => exact congrFun he i
        | last =>
          simpa only [positions,initial_last] using hl.endpoint_eq
      exact ⟨x,U,hu,hl.confines B hi,by rw [h₀]; exact hP _ hl.gain hp⟩
    simp [hv,he]
  simp [he]

end
end KPZ.ObservedPaths
