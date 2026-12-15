module

public import KPZ.Response.Exterior
public import KPZ.Response.Vacancy

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks

namespace Experiment

def Confined (e : Experiment κ) (F : CutFrame) (z : ℤ) (r R : ℕ) (L : ℝ) :=
  e.A.Confined F z r R L ∧ e.B.Confined F z r R L

/-- The two prefix arrays and the common suffix array agree modulo
one additive constant for each array. -/
def Exterior (e f : Experiment κ) (F G : CutFrame) (z t : ℤ) (r : ℕ) :=
  (∃ a, e.A.Prefix f.A F G z t r a) ∧ (∃ b, e.B.Prefix f.B F G z t r b) ∧
    ∃ c, F.Suffix G z t r c

variable {e f g : Experiment κ} {F G H : CutFrame} {z t u : ℤ} {r R : ℕ} {L : ℝ}

theorem confined_measurable (e : Experiment κ) (z : ℤ) (r R : ℕ) (L : ℝ) :
    MeasurableSet {F | e.Confined F z r R L} :=
  (e.A.confined_measurable z r R L).inter (e.B.confined_measurable z r R L)

theorem Exterior.refl (e : Experiment κ) (F : CutFrame) (z : ℤ) (r : ℕ) :
    e.Exterior e F F z 0 r :=
  ⟨⟨0,by simp [Prizes.Prefix]⟩,⟨0,by simp [Prizes.Prefix]⟩,0,by simp [CutFrame.Suffix]⟩

theorem Exterior.symm (h : e.Exterior f F G z t r) : f.Exterior e G F (z+t) (-t) r := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,c,hc⟩ := h
  exact ⟨⟨-a,ha.symm⟩,⟨-b,hb.symm⟩,-c,hc.symm⟩

theorem Exterior.trans (h : e.Exterior f F G z t r) (h' : f.Exterior g G H (z+t) u r) :
    e.Exterior g F H z (t+u) r := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,c,hc⟩ := h
  obtain ⟨⟨a',ha'⟩,⟨b',hb'⟩,c',hc'⟩ := h'
  have hm {x : ℤ} (hx : x ∈ window z r) : x+t ∈ window (z+t) r := by
    rw [mem_window] at hx ⊢
    omega
  refine ⟨⟨a+a',fun x hx => ?_⟩,⟨b+b',fun x hx => ?_⟩,c+c',fun x hx => ?_⟩
  · rw [← add_assoc,ha' _ (hm hx),ha _ hx,WithBot.coe_add,add_assoc]
  · rw [← add_assoc,hb' _ (hm hx),hb _ hx,WithBot.coe_add,add_assoc]
  · rw [← add_assoc,hc' _ (hm hx),hc _ hx,add_assoc]

theorem Exterior.options (h : e.Exterior f F G z t r)
    (hF : F.Valid) (hG : G.Valid) (hL : 0 ≤ L) (hi : F.Interior G z t R)
    (he : e.Confined F z r R L) (hf : f.Confined G (z+t) r R L) :
    e.OptionData f F.slices G.slices z t L := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,c,hc⟩ := h
  have hA : e.A.Matching f.A F G z t r R a c := ⟨hF,hG,hi,ha,hc⟩
  have hB : e.B.Matching f.B F G z t r R b c := ⟨hF,hG,hi,hb,hc⟩
  exact ⟨hA.aligned he.1 hf.1 hL,hB.aligned he.2 hf.2 hL⟩

/-- Deterministic local determination in (plc-local). -/
theorem Exterior.weights (h : e.Exterior f F G z t r)
    (hF : F.Valid) (hG : G.Valid) (hL : 0 ≤ L) (hi : F.Interior G z t R)
    (he : e.Confined F z r R L) (hf : f.Confined G (z+t) r R L) :
    e.truncatedX L z F.slices = f.truncatedX L (z+t) G.slices ∧
      e.Y z F.slices = f.Y (z+t) G.slices := by
  have hd := h.options hF hG hL hi he hf
  exact ⟨hd.truncatedX_eq hF.2.2 hG.2.2 hL,hd.Y_eq hF.2.2 hG.2.2 hL⟩

end Experiment

end Response

end
end KPZ
