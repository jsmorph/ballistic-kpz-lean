module

public import KPZ.Corner.Rectangle
public import KPZ.Corner.Unique

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open KPZDirectedLandscape.TASEP

variable {ι : Type} [Fintype ι] {r N : ℕ} (p : ι → Cell) (x : Fin r → Cell)

/-- All cells between a source and a target. -/
def targets : Shape :=
  Finset.univ.biUnion fun j => Finset.univ.biUnion fun i => Finset.Icc (p i) (x j)

theorem mem_targets {w : Cell} :
    w ∈ targets p x ↔ (∃ i, p i ≤ w) ∧ ∃ j, w ≤ x j := by
  simp only [targets,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_Icc]
  exact ⟨fun ⟨j,i,h,g⟩ => ⟨⟨i,h⟩,j,g⟩,fun ⟨⟨i,h⟩,j,g⟩ => ⟨j,i,h,g⟩⟩

theorem targets_fits {u : ℕ → ℤ}
    (h : ∀ w : Cell, w.2 < N → (u w.2 ≤ w.1 ↔ ∃ i, p i ≤ w))
    (hx : ∀ j, (x j).2 < N) : Fits u N (targets p x) := by
  constructor
  · intro w hw
    obtain ⟨hs,j,hj⟩ := (mem_targets p x).mp hw
    have hn := hj.2.trans_lt (hx j)
    exact ⟨hn,(h w hn).mpr hs⟩
  intro w hw y hy hu
  obtain ⟨_,j,hj⟩ := (mem_targets p x).mp hw
  have hv := hy.trans hj
  exact (mem_targets p x).mpr ⟨(h y (hv.2.trans_lt (hx j))).mp hu,j,hv⟩

theorem particle_targets (hx : ∀ j, (x j).2 < N)
    (hp : ∀ j, ∃ i, p i ≤ x j) (z : Config N) :
    z ∈ particleEvent N (targets p x) ↔
      ∀ j, (x j).1 - (x j).2 ≤ z.val ⟨(x j).2,hx j⟩ := by
  constructor
  · intro hz j
    have h := (mem_targets p x).mpr ⟨hp j,j,le_rfl⟩
    exact sub_le_iff_le_add.mpr (hz _ h ⟨_,hx j⟩ rfl)
  intro hz w hw k hk
  obtain ⟨_,j,hj⟩ := (mem_targets p x).mp hw
  have he : k ≤ (⟨(x j).2,hx j⟩ : Fin N) := Fin.le_def.mpr (hk.le.trans hj.2)
  exact hj.1.trans ((sub_le_iff_le_add.mp (hz j)).trans (displacement_antitone z he))

theorem finish_targets {Ω : Type*} {T : Cell → Ω → ℝ} {ω : Ω} {t : ℝ}
    (hp : ∀ j, ∃ i, p i ≤ x j)
    (hT : ∀ ⦃w v : Cell⦄, (∃ i, p i ≤ w) → w ≤ v → T w ω ≤ T v ω)
    (ht : 0 ≤ t) : finish T (targets p x) ω ≤ t ↔ ∀ j, T (x j) ω ≤ t := by
  rw [finish_le,and_iff_right ht]
  refine ⟨fun h j => h _ ((mem_targets p x).mpr ⟨hp j,j,le_rfl⟩),?_⟩
  intro h w hw
  obtain ⟨hs,j,hj⟩ := (mem_targets p x).mp hw
  exact (hT hs hj).trans (h j)

end
end KPZ.Corner
