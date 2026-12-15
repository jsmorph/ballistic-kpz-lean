module

public import KPZ.Response.AnnulusSeam
public import KPZ.Response.CoarseProject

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

def frames (Q : ℝ) (r : ℝ≥0) (z : Tile) := frame Q r z.1 z.2

theorem frames_uniform (Q : ℝ) (r : ℝ≥0) : Coarse.Uniform (frames Q r) r :=
  ⟨fun _ => rfl,fun _ => rfl⟩

def spacing (Q : ℝ) (r : ℝ≥0) :=
  1 + ⌈3*(r:ℝ)⌉₊ + 2*⌈Q*spatialWidth r⌉₊

variable {Q : ℝ} {r : ℝ≥0} {z w : Tile}

theorem spacing_pos (Q : ℝ) (r : ℝ≥0) : 0 < spacing Q r := by unfold spacing; omega

theorem spacing_bound (hQ : 0 ≤ Q) (hr : 1 ≤ r) :
    (spacing Q r:ℝ) ≤ (7+2*Q)*r := by
  have hs := spatialWidth_pos (zero_lt_one.trans_le hr)
  unfold spacing
  push_cast
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*(r:ℝ)),
    Nat.ceil_lt_add_one (by positivity : 0 ≤ Q*spatialWidth r),
    mul_le_mul_of_nonneg_left (spatialWidth_le r) hQ,show (1:ℝ) ≤ r by exact_mod_cast hr]

def residue (Q : ℝ) (r : ℝ≥0) (x : ℤ) : Fin (spacing Q r) :=
  let h₀ : (0:ℤ) < spacing Q r := by exact_mod_cast spacing_pos Q r
  ⟨(x % (spacing Q r:ℤ)).toNat,(Int.toNat_lt (Int.emod_nonneg _ h₀.ne')).mpr
    (Int.emod_lt_of_pos _ h₀)⟩

def color (Q : ℝ) (r : ℝ≥0) (z : Tile) := (residue Q r z.1,residue Q r z.2)

private theorem residue_eq {x y : ℤ} (h : residue Q r x = residue Q r y)
    (hs : (y-x).natAbs < spacing Q r) : x = y := by
  have h₀ : (0:ℤ) < spacing Q r := by exact_mod_cast spacing_pos Q r
  have he : x ≡ y [ZMOD (spacing Q r:ℤ)] := by
    have hv := congrArg (fun i : Fin (spacing Q r) => (i.val:ℤ)) h
    simpa only [Int.ModEq,residue,Int.toNat_of_nonneg (Int.emod_nonneg _ h₀.ne')] using hv
  by_contra hn
  have hh := Int.natAbs_le_of_dvd_ne_zero he.dvd (sub_ne_zero.mpr (Ne.symm hn))
  exact hs.not_ge (by simpa using hh)

theorem color_unique (h : Coarse.Linked (frames Q r z) (frames Q r w))
    (hc : color Q r z = color Q r w) : z = w := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp h₃
  simp only [frames,frame,mem_window] at h₁ h₂ hx hx'
  have hh : |(w.1:ℝ)-z.1| ≤ 3*r := abs_le.mpr
    ⟨by linarith only [h₂],by linarith only [h₁]⟩
  have hh' := Band.mem_window_of_real (hh.trans (Nat.le_ceil _))
  rw [mem_window] at hh'
  exact Prod.ext (residue_eq (congrArg Prod.fst hc) (by unfold spacing; omega))
    (residue_eq (congrArg Prod.snd hc) (by unfold spacing; omega))

theorem color_packed (s : Finset Tile) (c : Fin (spacing Q r) × Fin (spacing Q r)) :
    Coarse.Packed (s.filter (fun z => color Q r z = c)) (frames Q r) 1 := by
  classical
  intro i hi
  have he := (Finset.mem_filter.mp hi).2
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨ha,hl⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hr⟩ := Finset.mem_filter.mp hb
  exact (color_unique hl (he.trans (Finset.mem_filter.mp ha).2.symm)).symm.trans
    (color_unique hr (he.trans (Finset.mem_filter.mp hb).2.symm))

end Annulus

end Coordinates

end Response

end
end KPZ
