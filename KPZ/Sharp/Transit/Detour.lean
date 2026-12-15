module

public import KPZ.Sharp.Transit.Spare

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}
  {A B H : ℝ}

theorem charged_cross (hg : FrameAt g c) (h : Clear c u s A B H ω) :
    Spend g c (Choice.center u) ω (observed hg u s ω)
      (slotMark c (observed hg u (!s)) 64 ω)
      (127*H+gap hg u s ω-gap hg u (!s) (later c 64 ω)) := by
  have ht : (slotMark c (observed hg u (!s)) 64 ω).point =
      (slotMark c (issued hg u (!s)) 64 ω).point := by
    simp only [slotMark,Marked.shift,issued_point]
  apply ((cross hg h).relabel (issued_point hg u s ω).symm ht).mono
  simp only [gap,slotMark,Marked.shift]
  exact le_of_eq (by ring)

theorem return_cross (hg : FrameAt g c) (h : Clear c u true A B H (later c 19936 ω)) :
    Spend g c (Choice.center u) ω (slotMark c (observed hg u true) 19936 ω)
      (slotMark c (observed hg u false) 20000 ω)
      (127*H+gap hg u true (later c 19936 ω)-gap hg u false (later c 20000 ω)) := by
  have he := (charged_cross hg h).shift
  rw [Bool.not_true,later_add,← slotMark_add,show (64:ℤ)+19936 = 20000 by rfl] at he
  exact he

theorem detour (hg : FrameAt g c) (ha : H ≤ A) (h : ¬ failed hg u A B H ω) :
    Spend g c (Choice.center u) ω (observed hg u false ω)
      (slotMark c (observed hg u false) Output.width ω) (replacement c u H ω) := by
  obtain ⟨h₁,h₂,h₃⟩ := passed hg ha h
  have hf := charged_cross hg h₁
  rw [Bool.not_false] at hf
  apply ((hf.append (spare_run hg u ω)).append (return_cross hg h₂)).mono
  have h₄ := le_abs_self (gap hg u false ω-gap hg u false (later c 20000 ω))
  have h₅ := neg_le_abs (gap hg u true (later c 64 ω)-gap hg u true (later c 19936 ω))
  unfold mismatch at h₃
  unfold replacement
  linarith only [h₃,h₄,h₅]

end
end KPZ.Sharp.Transit
