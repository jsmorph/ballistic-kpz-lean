module

public import KPZ.Gain.Translations

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Gain

structure Partition (s : ℝ≥0) (K : Type*) where
  tag : ℤ → K
  box : K → Box
  active : K → Prop
  center : K → ℤ

variable {s : ℝ≥0} {K : Type*}

def Partition.hit (P : Partition s K) (k : K) (x : ℤ) (R : ℝ) :=
  P.active k ∧ ∃ y : ℤ, P.tag y = k ∧ |(y:ℝ)-x| ≤ R*spatialWidth s

def Partition.padded (P : Partition s K) (x : ℤ) (R : ℝ) :=
  P.active (P.tag x) ∧ ∀ y : ℤ, |(y:ℝ)-x| ≤ R*spatialWidth s → P.tag y = P.tag x

open Classical in
structure Partition.Fits [Fintype K] (P : Partition s K) (L M T : ℕ) : Prop where
  mem : ∀ k y, y ∈ P.box k ↔ P.active k ∧ P.tag y = k
  near : ∀ k y, y ∈ P.box k → |(y:ℝ)-P.center k| ≤ L*spatialWidth s
  hits : ∀ x R, 1 ≤ R → ((Finset.univ.filter fun k => P.hit k x R).card : ℝ) ≤ 24*R
  shifts : ∀ k x R, 1 ≤ R →
    ((Finset.univ.filter fun m : Fin M => P.hit k (x+column s m.val) R).card : ℝ) ≤ 24*(L+R)
  misses : ∀ x R, 1 ≤ R →
    ((Finset.univ.filter fun m : Fin M => ¬P.padded (x+column s m.val) R).card : ℝ) ≤
      M*24*(R/L+|(x:ℝ)|/(T*spatialWidth s))

theorem Partition.Fits.padded {P : Partition s K} {L M T : ℕ} [Fintype K]
    (h : P.Fits L M T) {x : ℤ} {R : ℝ} (hp : P.padded x R) :
    ∀ y : ℤ, |(y:ℝ)-x| ≤ R*spatialWidth s → y ∈ P.box (P.tag x) :=
  fun y hy => (h.mem _ _).mpr ⟨hp.1,hp.2 y hy⟩

end
end KPZ.Range
