module

public import KPZDirectedLandscape.TASEP.Height.Defs2
public import KPZDirectedLandscape.TASEP.Height.Labels
public import KPZDirectedLandscape.KPZFixedPoint.SingleWedge.OffSite
public import KPZDirectedLandscape.KPZFixedPoint.Recenter.WedgeCoordinates
import KPZDirectedLandscape.TASEP.Height.Bounds

@[expose] public section

namespace KPZ.Corner

open KPZDirectedLandscape.TASEP KPZDirectedLandscape.KPZFixedPoint
noncomputable section

def packed := packedWedge (singleWedge 0 0)

def width (ε : Positive) := (packedSites packed ε).card

def start (ε : Positive) : Config (width ε) := configOfSites (packedSites packed ε)

def idxK (ε t : Positive) (x b : ℝ) :=
  (observationLabel packed ε t x b - 1).toNat

def idxM (ε t : Positive) (x b : ℝ) :=
  (observationLabel packed ε t x b + latticeObservation packed ε x - 1).toNat

private theorem time_zero (i : Fin ((singleWedge 0 0).sites.card - 1 + 1)) :
    packed.time i = 0 := by
  have h {x : ℝ} (hx : x ∈ (singleWedge 0 0).sites) : x = 0 := Finset.mem_singleton.mp hx
  simp only [packed,packedWedge]
  exact sub_eq_zero.mpr ((h (Finset.max'_mem _ _)).trans
    (h (Finset.orderEmbOfFin_mem _ _ _)).symm)

theorem initial_height (ε : Positive) (z : ℤ) : packedInitialHeight packed ε z = -|z| := by
  obtain ⟨i,hi⟩ := packedInitialHeight_exists_cone packed ε z
  have hh : packed.height i = 0 := rfl
  rw [hi]
  simp [latticePeakHeight,latticePeak,hh,time_zero]

theorem observation_zero (ε : Positive) (x : ℝ) :
    latticeObservation packed ε x = ⌊2*x/ε.val⌋ := by
  simp [latticeObservation,time_zero]

theorem label_zero (ε t : Positive) (x b : ℝ) :
    observationLabel packed ε t x b =
      ⌈(t.val / (ε.val * Real.sqrt ε.val) - (⌊2*x/ε.val⌋ : ℤ) - b / Real.sqrt ε.val) / 2⌉ := by
  rw [observationLabel,packed_right_intercept_eq,initial_height,observation_zero]
  simp [sub_eq_add_neg,add_comm]

end
end KPZ.Corner
