module

public import KPZ.Corner.Weights
public import KPZ.Corner.Completion
public import KPZ.Corner.Recurrence

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Reference ReferenceSpatial LPPDifferentiability

variable {x : Cell} {z z' : Environment} {D : Shape}

private theorem previous_congr (h : ∀ y : Cell, y < x → 0 ≤ y.1 → arrival y z = arrival y z') :
    previous x z = previous x z' := by
  have he (y : Cell) (hy : y < x) : arrival y z = arrival y z' := by
    rcases lt_or_ge y.1 0 with h₁ | h₁
    · simp [arrival,h₁]
    exact h y hy h₁
  unfold previous
  congr 1
  · exact he _ ⟨⟨by dsimp; omega,le_rfl⟩,fun h => by have := h.1; dsimp at this; omega⟩
  split
  · rfl
  next hx =>
    exact he _ ⟨⟨le_rfl,Nat.sub_le _ _⟩,fun h => by have := h.2; dsimp at this; omega⟩

private theorem arrival_congr (hz : ∀ i j, 0 < z i j) (hz' : ∀ i j, 0 < z' i j)
    (he : ∀ q : Site, q ≠ site x → z q.1 q.2 = z' q.1 q.2)
    {y : Cell} (hy : 0 ≤ y.1) (hxy : ¬ x ≤ y) : arrival y z = arrival y z' := by
  rw [recurrence (fun i j => (hz i j).le) hy,recurrence (fun i j => (hz' i j).le) hy]
  refine congrArg₂ (· + ·) (previous_congr ?_) (he (site y) fun h => hxy (site_inj h).ge)
  intro w hw hw₀
  exact arrival_congr hz hz' he hw₀ (fun h => hxy (h.trans hw.le))
termination_by y.1.toNat + y.2
decreasing_by
  have h₁ := hw.le.1
  have h₂ := hw.le.2
  have hn : w.1 ≠ y.1 ∨ w.2 ≠ y.2 := by
    by_contra! he
    exact hw.ne (Prod.ext he.1 he.2)
  omega

theorem independent_corner {N : ℕ} (hD : Fits (fun _ => 0) N D) (hx : x ∈ corners D) :
    IndepFun (fun z : Environment => z (site x).1 (site x).2)
      (fun z => (previous x z,finish arrival (D.erase x) z)) field := by
  apply weight_independent _ ((continuous_previous _).measurable.prodMk
    (measurable_finish (fun y => (continuous_arrival y).measurable) _))
  intro z z' hz hz' he
  refine Prod.ext (previous_congr fun y hy hy₀ => arrival_congr hz hz' he hy₀ hy.not_ge) ?_
  have ht (y : Cell) (hy : y ∈ D.erase x) : arrival y z = arrival y z' := by
    obtain ⟨hn,hy⟩ := Finset.mem_erase.mp hy
    exact arrival_congr hz hz' he (hD.1 y hy).2 (fun h => hn ((mem_corners.mp hx).2 y hy h))
  apply le_antisymm
  · exact finish_le.mpr ⟨finish_nonneg _ _ _,fun y hy => (ht y hy).trans_le (le_finish _ _ hy)⟩
  exact finish_le.mpr ⟨finish_nonneg _ _ _,fun y hy => (ht y hy).symm.trans_le (le_finish _ _ hy)⟩

theorem arrival_solves (N : ℕ) :
    Solves (fun _ => 0) N (completion field arrival) := by
  apply completion_solves (fun x => (continuous_arrival x).measurable)
  · intro D hD
    filter_upwards [positive] with z hz
    exact ⟨fun x hx => arrival_pos hz (hD.1 x hx).2,
      fun x hx _ _ h => arrival_lt hz (hD.1 x hx).2 h⟩
  intro D hD x hx
  have hw := weight_law (site x)
  refine ⟨previous x,_,(continuous_previous x).measurable,⟨hw.measurable.aemeasurable,hw.map_eq⟩,
    independent_corner hD hx,?_⟩
  filter_upwards [positive] with z hz
  have hn := fun i j => (hz i j).le
  have hm := (mem_corners.mp hx).1
  exact ⟨(previous_bounds hn hD hm).1,(previous_bounds hn hD hm).2,
    recurrence hn (hD.1 x hm).2⟩

end
end KPZ.Corner
