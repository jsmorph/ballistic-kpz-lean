module

public import KPZ.Corner.Basic
public import KPZDirectedLandscape.TASEP.Height.Defs2
import KPZDirectedLandscape.TASEP.Height.Bounds

@[expose] public section

namespace KPZ.Corner.Peaks

open KPZDirectedLandscape.TASEP
noncomputable section

variable {k : ℕ} (h : PackedWedge k) (ε : Positive)

def count := (packedSites h ε).card

def config : Config (count h ε) := configOfSites (packedSites h ε)

def intercept : ℤ := packedHeightOffset h ε + 2 * count h ε

def source (i : Fin (k+1)) : Cell :=
  let p := latticePeak h ε i
  let a := latticePeakHeight h ε i
  ((intercept h ε - a + p) / 2, ((intercept h ε - a - p) / 2).toNat)

theorem intercept_eq : intercept h ε = packedInitialHeight h ε 0 := by
  unfold intercept count
  exact_mod_cast packed_right_intercept_eq h ε

private theorem source_coords (i : Fin (k+1)) :
    (source h ε i).1 - (source h ε i).2 = latticePeak h ε i ∧
    (source h ε i).1 + (source h ε i).2 = intercept h ε - latticePeakHeight h ε i := by
  have hc : intercept h ε % 2 = 0 := by
    rw [intercept_eq,packedInitialHeight_mod_two]
    rfl
  have ha := packed_cone_le_initialHeight h ε 0 i
  rw [← intercept_eq,abs_of_nonneg (sub_nonneg.mpr (latticePeak_nonpos h ε i))] at ha
  simp only [source,latticePeakHeight] at ha ⊢
  omega

theorem source_diff (i : Fin (k+1)) :
    (source h ε i).1 - (source h ε i).2 = latticePeak h ε i :=
  (source_coords h ε i).1

theorem source_sum (i : Fin (k+1)) :
    (source h ε i).1 + (source h ε i).2 = intercept h ε - latticePeakHeight h ε i :=
  (source_coords h ε i).2

end
end KPZ.Corner.Peaks
