module

public import KPZ.Corner.Independent
public import KPZ.Corner.Unique
public import KPZ.Corner.Rectangle

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Reference KPZDirectedLandscape.TASEP

/-- The height events of packed TASEP are last-passage events in the unit exponential field. -/
theorem particle_passage {r N : ℕ} (hN : 0 < N) (y : Config N)
    (hy : ∀ i : Fin N, y.val i = -(i.val : ℤ) - 1)
    (m k : Fin r → ℕ) (hk : ∀ i, k i < N) {t : ℝ} (ht : 0 ≤ t) :
    particleProb y (rectangle m k) t = field.real {z | ∀ i, passage (m i) (k i) z ≤ t} := by
  have hp := particle_solves hN y (fun _ => 0) (fun i => by rw [hy]; ring)
  rw [hp.unique (arrival_solves N) _ (rectangle_fits m k hk) t ht]
  apply measureReal_congr
  filter_upwards [positive] with z hz
  have ha : ∀ ⦃x y : Cell⦄, 0 ≤ x.1 → x ≤ y → arrival x z ≤ arrival y z := by
    intro x y hx hxy
    rcases hxy.eq_or_lt with rfl|h
    · exact le_rfl
    exact (arrival_lt hz hx h).le
  change finish arrival (rectangle m k) z ≤ t ↔ ∀ i, passage (m i) (k i) z ≤ t
  rw [finish_rectangle m k ha ht]
  simp [arrival,not_lt.mpr (Int.natCast_nonneg _)]

theorem position_passage {r N : ℕ} (hN : 0 < N) (y : Config N)
    (hy : ∀ i : Fin N, y.val i = -(i.val : ℤ) - 1)
    (m k : Fin r → ℕ) (hk : ∀ i, k i < N) {t : ℝ} (ht : 0 ≤ t) :
    (law t.toNNReal y).real {z | ∀ i, (m i : ℤ) - k i ≤ z.val ⟨k i,hk i⟩} =
      field.real {z | ∀ i, passage (m i) (k i) z ≤ t} := by
  rw [← particle_passage hN y hy m k hk ht,particleProb]
  congr 1
  exact Set.ext fun z => (particle_rectangle m k hk z).symm

end
end KPZ.Corner
