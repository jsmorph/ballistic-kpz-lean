module

public import KPZ.NestReplace.Basic

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse Band

variable {S : Set ℝ} {y z : Input} {i j x : ℤ} {u v a b K L N : ℝ}
  {p q w f : List Move} {J : Problem N} {F : Frame} {e : Ends} {D : Box}

theorem adj.self (h : x ∈ D) : adj D x := ⟨x,h,by simp⟩

private theorem dest_adj (a : Move) (x : ℤ) : |a.dest x - x| ≤ 1 := by
  cases a <;> simp [Move.dest]

theorem before_hit (h : Hits D x w) :
    ∃ f g, w = f++g ∧ adj D (endpoint x f) ∧ Hits D (endpoint x f) g ∧
      (f = [] ∨ Avoids D x f) := by
  induction w generalizing x with
  | nil =>
    obtain ⟨i,hi,r,s,he,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact ⟨[],[],rfl,adj.self hi,Hits.start hi,.inl rfl⟩
  | cons a w ih =>
    by_cases hx : x ∈ D
    · exact ⟨[],_,rfl,adj.self hx,h,.inl rfl⟩
    by_cases hd : a.dest x ∈ D
    · exact ⟨[],_,rfl,⟨_,hd,by rw [abs_sub_comm]; exact dest_adj a x⟩,h,.inl rfl⟩
    obtain ⟨i,hi,hv⟩ := h
    have hy : visits (a.dest x) w i :=
      (visits.cons_iff.mp hv).resolve_left (fun he => hx (he.symm ▸ hi))
    obtain ⟨f,g,rfl,he,hh,ha⟩ := ih ⟨i,hi,hy⟩
    refine ⟨a::f,g,rfl,he,hh,.inr (Avoids.cons ?_ hx)⟩
    rcases ha with rfl|ha
    · rintro _ ⟨r,s,h₀,rfl⟩
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h₀.symm
      exact hd
    exact ha

theorem after_hit (h : Hits D x w) :
    ∃ f g, w = f++g ∧ adj D (endpoint x f) ∧ (g = [] ∨ Avoids D (endpoint x f) g) := by
  induction w generalizing x with
  | nil =>
    obtain ⟨i,hi,r,s,he,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact ⟨[],[],rfl,adj.self hi,.inl rfl⟩
  | cons a w ih =>
    by_cases hy : Hits D (a.dest x) w
    · obtain ⟨f,g,rfl,he,ha⟩ := ih hy
      exact ⟨a::f,g,rfl,he,ha⟩
    obtain ⟨i,hi,hv⟩ := h
    obtain rfl := (visits.cons_iff.mp hv).resolve_right (fun h => hy ⟨i,hi,h⟩)
    exact ⟨[a],w,rfl,⟨x,hi,dest_adj a x⟩,.inr (avoids_iff.mpr hy)⟩


end Nest

end Coordinates

end Response

end
end KPZ
