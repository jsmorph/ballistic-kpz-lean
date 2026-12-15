module

public import KPZ.Sharp.Choice.Basic

@[expose] public section

namespace KPZ.Sharp.Choice

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Output ProbabilityTheory

variable {g : Grid} {c : Setup} {b C A B J δ ζ : ℝ} {p : Primary g c b C}
  {ω η : Inputs} {i j : ℤ}

def neighbors := Finset.Icc (-20000:ℤ) 20000

def previous := Finset.Icc (-24000:ℤ) (-4001)

def replacements := Finset.Icc (-12000:ℤ) (-8000)

namespace Primary

theorem flag_cover (h : p.flag A (later c i ω)) :
    (∃ j ∈ previous, p.flag A (later c (j+i) ω)) ∨
      ∃ j ∈ replacements, p.start A (later c (j+i) ω) := by
  let E (k : ℤ) := i-4000 ≤ k ∧ k ≤ i ∧ p.flag A (later c k ω)
  have hb : ∃ l, ∀ k, E k → l ≤ k := ⟨i-4000,fun k hk => hk.1⟩
  obtain ⟨k,⟨hk₁,hk₂,hk₃⟩,hmin⟩ := Int.exists_least_of_bdd hb ⟨i,by omega,le_rfl,h⟩
  by_cases hs : p.start A (later c (k-8000) ω)
  · exact .inr ⟨k-8000-i,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by rwa [sub_add_cancel]⟩
  rw [p.start_iff,sub_add_cancel] at hs
  have ht : ¬∀ j : ℤ, k-8000-12000 ≤ j → j < k → ¬p.flag A (later c j ω) :=
    fun hx => hs ⟨hk₃,hx⟩
  push Not at ht
  obtain ⟨l,hl₁,hl₂,hl₃⟩ := ht
  have he : l < i-4000 := lt_of_not_ge fun hu => hl₂.not_ge (hmin l ⟨hu,by omega,hl₃⟩)
  exact .inl ⟨l-i,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by rwa [sub_add_cancel]⟩

theorem start_eq (ha : (p.groups A).active ω) (hs : p.start A (later c j ω))
    (hj : j ≤ i) (hj' : i < j+(Output.width:ℤ)) (hi : 0 ≤ i)
    (hi' : i < ((p.groups A).size ω:ℤ)) : j = 0 := by
  have ht : (p.groups A).active (later c 0 ω) := by simpa
  have hu := (p.groups A).starts_active (ω := ω) (i := j) hs
  have hv : (p.groups A).next ω 0 = (p.groups A).size ω := by simp [Groups.next]
  rcases lt_trichotomy j 0 with he|he|he
  · have hl := (p.groups A).next_le ht he
    have hh : (p.groups A).start (later c j ω) := hs
    rw [Groups.next,Groups.size,ite_eq_left hh] at hl
    omega
  · exact he
  have := (p.groups A).next_le hu he
  omega

end Primary

namespace Plan

variable (l : Plan p A B J δ ζ)

theorem retained (ha : (p.groups A).active ω) (hr : p.start A ω → l.fail ω)
    (hi : 0 ≤ i) (hi' : i < ((p.groups A).size ω:ℤ)) (h : p.flag A (later c i ω)) :
    (∃ j ∈ previous, p.flag A (later c j (later c i ω))) ∨
      ∃ j ∈ replacements, l.fail (later c j (later c i ω)) := by
  simp_rw [later_add]
  rcases Primary.flag_cover h with hf|⟨j,hj,hs⟩
  · exact .inl hf
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  have he := Primary.start_eq ha hs (by omega) (by unfold Output.width; omega) hi hi'
  rw [he,later_zero] at hs
  exact .inr ⟨j,hj,by rw [he,later_zero]; exact hr hs⟩

end Plan

end
end KPZ.Sharp.Choice
