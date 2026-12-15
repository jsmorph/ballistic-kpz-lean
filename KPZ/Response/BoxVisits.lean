module

public import KPZ.Response.LineMeeting

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Coarse

open Band

variable {B A D : Box} {c x : ℤ} {w r f g : List Move} {t : ℝ≥0}

def Hits (B : Box) (x : ℤ) (w : List Move) := ∃ i ∈ B, visits x w i

def Avoids (B : Box) (x : ℤ) (w : List Move) := ∀ i, visits x w i → i ∉ B

theorem avoids_iff : Avoids B x w ↔ ¬ Hits B x w :=
  ⟨fun h ⟨i,hi,hv⟩ => h i hv hi,fun h i hv hi => h ⟨i,hi,hv⟩⟩

theorem Hits.start (h : x ∈ B) : Hits B x w := ⟨x,h,visits.start _ _⟩

theorem Hits.finish (h : endpoint x w ∈ B) : Hits B x w :=
  ⟨_,h,visits.finish _ _⟩

theorem Avoids.subset (h : Avoids B x w) (hD : D ⊆ B) : Avoids D x w :=
  fun i hv hi => h i hv (hD hi)

theorem Avoids.cons {a : Move} (h : Avoids B (a.dest x) w) (hx : x ∉ B) :
    Avoids B x (a::w) := by
  intro i hi
  rcases visits.cons_iff.mp hi with rfl|hi
  · exact hx
  exact h _ hi

def core (t : ℝ≥0) (c : ℤ) := window c (Band.radius t+1)

theorem inner_core (t : ℝ≥0) (c : ℤ) : inner t c ⊆ core t c :=
  fun _ hi => mem_window.mpr ((mem_window.mp hi).trans (Nat.le_succ _))

theorem core_outer (ht : 1 ≤ Band.radius t) (c : ℤ) : core t c ⊆ outer t c :=
  fun _ hi => mem_window.mpr ((mem_window.mp hi).trans (by omega))

private theorem neighbor {a : Move} (hx : x ∉ core t c) : a.dest x ∉ inner t c := by
  rw [core,mem_window] at hx
  rw [Band.inner,mem_window]
  cases a <;> simp only [Move.dest] <;> omega

private theorem neighbor' {a : Move} (hx : a.dest x ∉ core t c) : x ∉ inner t c := by
  rw [core,mem_window] at hx
  rw [Band.inner,mem_window]
  cases a <;> simp only [Move.dest] at hx <;> omega

theorem first (h : Hits (core t c) x w) :
    ∃ f g, w = f++g ∧ endpoint x f ∈ core t c ∧ (f = [] ∨ Avoids (inner t c) x f) := by
  induction w generalizing x with
  | nil =>
    obtain ⟨i,hi,r,s,he,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact ⟨[],[],rfl,hi,Or.inl rfl⟩
  | cons a w ih =>
    by_cases hx : x ∈ core t c
    · exact ⟨[],_,rfl,hx,Or.inl rfl⟩
    obtain ⟨i,hi,hv⟩ := h
    have hy : visits (a.dest x) w i :=
      (visits.cons_iff.mp hv).resolve_left (fun he => hx (he.symm ▸ hi))
    obtain ⟨f,g,rfl,he,ha⟩ := ih ⟨i,hi,hy⟩
    refine ⟨a::f,g,rfl,he,Or.inr (Avoids.cons ?_ (fun h => hx (inner_core _ _ h)))⟩
    rcases ha with rfl|ha
    · rintro _ ⟨r,s,hh,rfl⟩
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hh.symm
      exact neighbor hx
    exact ha

theorem last (h : Hits (core t c) x w) :
    ∃ f g, w = f++g ∧ endpoint x f ∈ core t c ∧
      (g = [] ∨ Avoids (inner t c) (endpoint x f) g) := by
  induction w generalizing x with
  | nil =>
    obtain ⟨i,hi,r,s,he,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact ⟨[],[],rfl,hi,Or.inl rfl⟩
  | cons a w ih =>
    by_cases hy : Hits (core t c) (a.dest x) w
    · obtain ⟨f,g,rfl,he,ha⟩ := ih hy
      exact ⟨a::f,g,rfl,he,ha⟩
    obtain ⟨i,hi,hv⟩ := h
    obtain rfl := (visits.cons_iff.mp hv).resolve_right (fun h => hy ⟨i,hi,h⟩)
    have he := avoids_iff.mpr hy
    exact ⟨[],_,rfl,hi,Or.inr ((he.subset (inner_core _ _)).cons
      (neighbor' (he _ (visits.start _ _))))⟩

theorem exit {R : ℕ} (hx : x ∈ window c R) (h : ¬ inside (window c R) x w) :
    ∃ f g, w = f++g ∧ inside (window c R) x f ∧ (endpoint x f-c).natAbs = R := by
  induction w generalizing x with
  | nil => exact (h hx).elim
  | cons a w ih =>
    by_cases hy : a.dest x ∈ window c R
    · obtain ⟨f,g,rfl,hf,he⟩ := ih hy (fun hw => h ⟨hx,hw⟩)
      exact ⟨a::f,g,rfl,⟨hx,hf⟩,he⟩
    refine ⟨[],_,rfl,hx,?_⟩
    rw [mem_window] at hx hy
    cases a <;> simp only [Move.dest,endpoint] at * <;> omega

theorem far (ht : 1 ≤ Band.radius t) (hx : x ∈ core t c)
    (he : (endpoint x w-c).natAbs = 4*Band.radius t) :
    spatialWidth t ≤ travel w ∧ w ≠ [] ∧ endpoint x w ∉ core t c := by
  rw [core,mem_window] at hx
  have hd : Band.radius t + 1 ≤ (endpoint x w-x).natAbs := by omega
  refine ⟨?_,?_,by rw [core,mem_window]; omega⟩
  · rw [← displacement x]
    exact (Nat.lt_floor_add_one (spatialWidth t)).le.trans (by
      simpa [Band.radius] using (Nat.cast_le (α := ℝ)).mpr hd)
  intro hw
  simp [hw,endpoint] at hd

end Coarse

end Coordinates

end Response

end
end KPZ
