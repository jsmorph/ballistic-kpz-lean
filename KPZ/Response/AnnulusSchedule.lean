module

public import KPZ.Response.AnnulusParity
public import KPZ.Response.CoarseFrame

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

def frame (B : ℝ) (r : ℝ≥0) (i x : ℤ) : Coarse.Frame :=
  ⟨r,x,i-20*(r:ℝ),i-20*(r:ℝ)+r,window x ⌈B*spatialWidth r⌉₊⟩

structure Schedule (g : Ratio) (r : ℕ → ℝ≥0) : Prop where
  unit : 1 ≤ r 0
  next : ∀ k, r (k+1) = g.K*r k
  integer : ∀ k, ∃ n : ℤ, (r k:ℝ) = n

def target {m : ℕ} (j : Fin m) := m+j.val

theorem target_lo {m : ℕ} (j : Fin m) : m ≤ target j := Nat.le_add_right _ _

theorem target_hi {m : ℕ} (j : Fin m) : target j < 2*m := by
  unfold target
  omega

theorem target_injective {m : ℕ} (k : ℕ) :
    Function.Injective (fun j : Fin m => offset k (target j)) := by
  intro i j h
  have hi : i.val = j.val := by simpa [offset,target] using h
  exact Fin.ext hi

variable {g : Ratio} {r : ℕ → ℝ≥0} {k l : ℕ} {i x : ℤ} {S : Set ℝ} {B : ℝ}

theorem Ratio.frame_tiles :
    (frame B (r k) i x).tiles ⊆ (g.zone S (r k) i x).tiles := by
  have hK : (20:ℝ) ≤ (g.K:ℝ)^2 := by nlinarith only [g.size]
  have hh : 20*(r k:ℝ) ≤ g.K*(g.K*(r k:ℝ)) := by
    rw [← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right hK (r k).coe_nonneg
  intro t h
  exact ⟨(Int.floor_mono (by simp only [Ratio.zone,frame]; linarith only [hh] :
    (g.zone S (r k) i x).u ≤ (frame B (r k) i x).u)).trans h.1,
    h.2.1.trans_le (Int.ceil_mono (by
      simp only [Ratio.zone,frame]
      linarith [(r k).coe_nonneg]))⟩

namespace Schedule

variable (h : Schedule g r)

include h

theorem mono : Monotone r :=
  monotone_nat_of_le_succ fun k => (g.le (r k)).trans_eq (h.next k).symm

theorem large (k : ℕ) : 1 ≤ r k := h.unit.trans (h.mono (Nat.zero_le _))

theorem two (k : ℕ) : r (k+2) = g.K*(g.K*r k) := by rw [h.next,h.next]

theorem disjoint (hk : k+2 ≤ l) :
    Disjoint (g.zone S (r k) i x).tiles (g.zone S (r l) i x).tiles := by
  have hs : (r (k+2):ℝ) ≤ r l := NNReal.coe_le_coe.mpr (h.mono hk)
  have he : (r (k+2):ℝ) = g.K*(g.K*(r k:ℝ)) := by simp [h.two k]
  obtain ⟨n,hn⟩ := h.integer (k+2)
  have hh : ⌈(g.zone S (r l) i x).v⌉ ≤ ⌊(g.zone S (r k) i x).u⌋ := by
    simp only [Ratio.zone,← he,hn]
    rw [← Int.cast_sub,Int.floor_intCast,Int.ceil_le,Int.cast_sub]
    linarith only [hs,hn]
  exact Set.disjoint_left.mpr fun _ hu hv => (hv.2.trans_le (hh.trans hu.1)).false

theorem parity {m : ℕ} (k l : Fin m) (hne : k ≠ l)
    (he : k.val % 2 = l.val % 2) :
    Disjoint (g.zone S (r k.val) i x).tiles (g.zone S (r l.val) i x).tiles := by
  rcases (by omega : k.val+2 ≤ l.val ∨ l.val+2 ≤ k.val) with h₁|h₁
  · exact h.disjoint h₁
  exact (h.disjoint h₁).symm

end Schedule

end Annulus

end Coordinates

end Response

end
end KPZ
