module

public import KPZ.Response.Benchmark

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks

namespace Experiment

open Intervals

/-- A feasible seam and the two deficits in (plc-near). -/
def Near (e : Experiment κ) (z : ℤ) (p : Slices) (r : ℝ) : Prop :=
  (∃ b, e.Seam z b p.1) ∧
    e.A.free (join p) - e.A.prefixScore z p - flatLevel z p.2 ≤ r ∧
    e.B.free (join p) - e.B.prefixScore (z+1) p - flatLevel (z+1) p.2 ≤ r

variable {e : Experiment κ} {z j x y : ℤ} {b R : ℝ} {p : Slices}

theorem P_pair (p : Slices) (z : ℤ) (hx : z-2 ≤ x ∧ x ≤ z+2)
    (hy : z-2 ≤ y ∧ y ≤ z+2) :
    flatLevel x p.2 - flatLevel y p.2 + 1 ≤ 2*P z p := by
  linarith only [P_le p z hx,P_le p z hy,le_abs_self (flatLevel x p.2 - flatLevel z p.2),
    neg_le_abs (flatLevel y p.2 - flatLevel z p.2)]

theorem extra_upper (e : Experiment κ) (p : Slices) (z : ℤ) (b : ℝ)
    (hy : y = z ∨ y = z+1) :
    e.extra z y b p ≤ e.A.prefixScore z p + flatLevel z p.2 + 2*P z p ∧
      e.extra z y b p ≤ e.B.prefixScore (z+1) p + b + flatLevel (z+1) p.2 + 2*P z p := by
  let w := e.vacancy z y b p.1
  have hw : z-2 ≤ w ∧ w ≤ z+2 := by unfold w vacancy; split <;> omega
  change min (e.A.prefixScore z p) (e.B.prefixScore (z+1) p+b) + flatLevel w p.2 ≤ _ ∧
    min (e.A.prefixScore z p) (e.B.prefixScore (z+1) p+b) + flatLevel w p.2 ≤ _
  constructor
  · linarith only [P_pair p z hw (y := z) (by omega),
      min_le_left (e.A.prefixScore z p) (e.B.prefixScore (z+1) p+b)]
  · linarith only [P_pair p z hw (y := z+1) (by omega),
      min_le_right (e.A.prefixScore z p) (e.B.prefixScore (z+1) p+b)]

theorem xTerm_pos (hg : e.Gradient p R) (h : Marked p) (hy : y = z ∨ y = z+1)
    (hx : 0 < e.xTerm z j y b p) :
    e.Near z p (R + 2*P z p) ∧ |b - e.freeGap p| ≤ R + 2*P z p := by
  unfold xTerm at hx
  split at hx
  next hs =>
    have he : e.benchmark b p - R < e.extra z y b p :=
      (hg.lower h j b).trans_lt (sub_pos.mp (lt_of_not_ge fun hn =>
        hx.not_ge (max_le hn le_rfl)))
    obtain ⟨hu,hv⟩ := e.extra_upper p z b hy
    have h₁ := e.benchmark_left p b
    have h₂ := e.benchmark_right p b
    refine ⟨⟨⟨b,hs⟩,by linarith only [h₁,he,hu],by linarith only [h₂,he,hv]⟩,?_⟩
    rw [abs_le,freeGap]
    constructor
    · linarith only [h₁,he,hv,Prizes.prefix_le hs.right h.legal]
    · linarith only [h₂,he,hu,Prizes.prefix_le hs.left h.legal]
  next => exact (lt_irrefl _ hx).elim

theorem X_pos (hg : e.Gradient p R) (h : Marked p) (hx : 0 < e.X z p) :
    e.Near z p (R + 2*P z p) := by
  obtain ⟨b,hb⟩ : ∃ b, 0 < e.density z b p := by
    by_contra! hn
    exact hx.not_ge (integral_nonpos hn)
  rcases lt_or_ge 0 (e.xTerm z z (z+1) b p) with h₁|h₁
  · exact (xTerm_pos hg h (Or.inr rfl) h₁).1
  · unfold density at hb
    exact (xTerm_pos hg h (Or.inl rfl) (by linarith : 0 < e.xTerm z (z+1) z b p)).1

end Experiment

end Response

end
end KPZ
