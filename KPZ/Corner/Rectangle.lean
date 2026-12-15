module

public import KPZ.Corner.Particle
public import KPZ.Corner.Completion.Finish
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace KPZ.Corner

open KPZDirectedLandscape.TASEP
noncomputable section

variable {r N : ℕ} (m k : Fin r → ℕ)

def rectangle : Shape :=
  Finset.univ.biUnion fun i => Finset.Icc ((0,0) : Cell) ((m i : ℤ),k i)

theorem mem_rectangle {x : Cell} :
    x ∈ rectangle m k ↔ 0 ≤ x.1 ∧ ∃ i, x ≤ ((m i : ℤ),k i) := by
  simp only [rectangle,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_Icc,
    Prod.le_def,Nat.zero_le,and_true,exists_and_left]

theorem target_mem_rectangle (i : Fin r) :
    ((m i : ℤ),k i) ∈ rectangle m k :=
  (mem_rectangle m k).mpr ⟨Int.natCast_nonneg _,i,le_rfl⟩

theorem rectangle_fits (hk : ∀ i, k i < N) :
    Fits (fun _ => 0) N (rectangle m k) := by
  constructor
  · intro x hx
    obtain ⟨h₀,i,hi⟩ := (mem_rectangle m k).mp hx
    exact ⟨hi.2.trans_lt (hk i),h₀⟩
  intro x hx y hle hy
  obtain ⟨_,i,hi⟩ := (mem_rectangle m k).mp hx
  exact (mem_rectangle m k).mpr ⟨hy,i,hle.trans hi⟩

theorem particle_rectangle (hk : ∀ i, k i < N) (z : Config N) :
    z ∈ particleEvent N (rectangle m k) ↔
      ∀ i, (m i : ℤ) - k i ≤ z.val ⟨k i,hk i⟩ := by
  constructor
  · intro h i
    exact sub_le_iff_le_add.mpr (h _ (target_mem_rectangle m k i) ⟨k i,hk i⟩ rfl)
  intro h x hx j hj
  obtain ⟨_,i,hi⟩ := (mem_rectangle m k).mp hx
  have hji : j ≤ (⟨k i,hk i⟩ : Fin N) := Fin.le_def.mpr (hj.le.trans hi.2)
  exact hi.1.trans ((sub_le_iff_le_add.mp (h i)).trans (displacement_antitone z hji))

theorem finish_rectangle {Ω : Type*} {T : Cell → Ω → ℝ} {ω : Ω} {t : ℝ}
    (hT : ∀ ⦃x y : Cell⦄, 0 ≤ x.1 → x ≤ y → T x ω ≤ T y ω) (ht : 0 ≤ t) :
    finish T (rectangle m k) ω ≤ t ↔ ∀ i, T ((m i : ℤ),k i) ω ≤ t := by
  rw [finish_le,and_iff_right ht]
  refine ⟨fun h i => h _ (target_mem_rectangle m k i),?_⟩
  intro h x hx
  obtain ⟨h₀,i,hi⟩ := (mem_rectangle m k).mp hx
  exact (hT h₀ hi).trans (h i)

end
end KPZ.Corner
