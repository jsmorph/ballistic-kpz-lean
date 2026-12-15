module

public import KPZ.FreeWindow.Basic

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

theorem Allowed.sub (h : Allowed w a d π g) (ha : a ≤ e) (hd : f ≤ d) :
    Allowed w e f π g :=
  fun u v hu huv hv => h u v (ha.trans hu) huv (hv.trans hd)

theorem partition (hw : Regular w) (hs : Simple w) (had : a ≤ d) (D : Box) :
    ∃ t : ℕ → Icc a d, (t 0:ℝ) = a ∧ Monotone t ∧ (∃ m, (t m:ℝ) = d) ∧
      ∀ j, (read w (t j) (t (j+1)) D).length ≤ 1 := by
  let U (z : ℝ) := {u : ℝ | (w u D).length ≤ (w z D).length ∧
    (w z D).length ≤ (w u D).length + 1}
  let V (z : ℝ) := (Subtype.val : Icc a d → ℝ) ⁻¹' interior (U z)
  have ho (z : ℝ) : IsOpen (V z) := isOpen_interior.preimage continuous_subtype_val
  have hc : univ ⊆ ⋃ z, V z := by
    intro t _
    apply mem_iUnion.mpr
    refine ⟨t,?_⟩
    change (t:ℝ) ∈ interior (U t)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp (hw.right t D),
      eventually_nhdsWithin_iff.mp (hs t D)] with u hu hv
    rcases lt_trichotomy u (t:ℝ) with h|rfl|h
    · exact ⟨(hw.prefix h.le D).length_le,hv h⟩
    · exact ⟨le_rfl,Nat.le_succ _⟩
    · simp [U,hu h]
  obtain ⟨t,h₀,hm,⟨N,hN⟩,h⟩ := exists_monotone_Icc_subset_open_cover_Icc had ho hc
  refine ⟨t,h₀,hm,⟨N,hN N le_rfl⟩,?_⟩
  intro j
  obtain ⟨z,hz⟩ := h j
  have hj := hm (Nat.le_succ j)
  have h₁ : (t j:ℝ) ∈ U z := interior_subset (hz (left_mem_Icc.mpr hj))
  have h₂ : (t (j+1):ℝ) ∈ U z := interior_subset (hz (right_mem_Icc.mpr hj))
  rw [BoxBounds.read,List.length_drop]
  exact Nat.sub_le_iff_le_add'.mpr (h₂.1.trans h₁.2)

theorem Allowed.localize (h : Allowed w a d π g) (hw : Regular w) (hs : Simple w)
    (had : a ≤ d) (hD : ∀ t ∈ Icc a d, π t ∈ D ∧ ∀ M : Move, M.dest (π t) ∈ D) :
    Leg (read w a d D) (π a) (π d) (g d-g a) := by
  obtain ⟨t,h₀,hm,⟨N,hN⟩,hh⟩ := partition hw hs had D
  have hl (j : ℕ) : Leg (read w a (t j) D) (π a) (π (t j)) (g (t j)-g a) := by
    induction j with
    | zero =>
      rw [h₀,Nat.sub_self]
      exact Leg.wait _ _
    | succ j ih =>
      have hu : (t j:ℝ) ≤ t (j+1) := hm (Nat.le_succ j)
      have hg := (h a (t j) le_rfl (t j).2.1 (t j).2.2).1
      obtain ⟨hx,hy⟩ := h _ _ (t j).2.1 hu (t (j+1)).2.2
      obtain ⟨hi,hd⟩ := hD _ (t j).2
      have hd' := step (BoxBounds.consistent hw hu) hy hi hd (hh j)
      rw [read_append hw (t j).2.1 hu,show g (t (j+1))-g a =
        g (t j)-g a + (g (t (j+1))-g (t j)) by omega]
      exact ih.append hd'
  simpa only [hN] using hl N

end
end KPZ.FreeWindow
