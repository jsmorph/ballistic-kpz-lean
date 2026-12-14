module

public import KPZ.Response.Winner

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Intervals

namespace Experiment

def Coincident (e : Experiment) (p : Slices) := ∃ x, e.A.Last x p ∧ e.B.Last x p

def coincide (e : Experiment) : Slices → ℝ := {p | e.Coincident p}.indicator (fun _ => 1)

variable {e : Experiment} {x : ℤ} {ω : Slice} {p : Slices}

theorem coincident_measurable (e : Experiment) : MeasurableSet {p | e.Coincident p} := by
  simp only [Coincident,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun _ => (e.A.last_measurable _).inter (e.B.last_measurable _)

theorem coincide_controlled (e : Experiment) : ∃ c, Controlled e.coincide c := by
  obtain ⟨c,hc,hA,hB⟩ := ((eventually_ge_atTop 1).and
    (e.A.fits_eventually.and e.B.fits_eventually)).exists
  refine ⟨c,measurable_const.indicator e.coincident_measurable,hc,?_,?_⟩
  · intro L ω h p hp
    have he : e.Coincident p ↔
        e.Coincident (slab (p.1 (window 0 (8*(c+L)))),slab (p.2 (window 0 (8*(c+L))))) := by
      apply exists_congr
      intro x
      exact and_congr (hA.last_local h hp x (by omega)) (hB.last_local h hp x (by omega))
    simp only [coincide,Set.indicator,Set.mem_ofPred_eq]
    split <;> split <;> tauto
  · intro L p _ _
    have : 1 ≤ (c:ℝ) := by exact_mod_cast hc
    simp only [coincide,Set.indicator]
    split <;> simp <;> linarith [Nat.cast_nonneg (α := ℝ) L]

theorem coincide_initial (he : e.Separated) (hc : Consistent ω) (hd : ∀ i, FiniteDepth ω i) :
    e.coincide (empty,ω) = 0 := by
  apply Set.indicator_of_notMem
  rintro ⟨x,hA,hB⟩
  obtain ⟨i,hi,ei⟩ := hA.1.initial hc hd
  obtain ⟨j,hj,ej⟩ := hB.1.initial hc hd
  exact (he.ordered _ hi _ hj).ne (ei.trans ej.symm)

theorem coincident_final (hc : Consistent ω) (hd : ∀ i, FiniteDepth ω i) :
    e.Coincident (ω,empty) ↔ e.Merged ω := by
  have hA (x : ℤ) : e.A.Wins x (ω,empty) ↔ e.LeftEnd x ω := Prizes.wins_final hc hd
  have hB (x : ℤ) : e.B.Wins x (ω,empty) ↔ FreeEnd e.right x ω := by
    rw [Prizes.wins_final hc hd,free_B]
    simp [B]
  simp only [Coincident,Prizes.Last,hA,hB,Merged,LastEnd]
  exact exists_congr fun _ => by tauto

theorem merger_eq (he : e.Separated) (t : ℝ≥0) :
    Integrable (totalJump e.coincide) (law 0 t) ∧
      (∫ p, totalJump e.coincide p ∂law 0 t) = e.merger t := by
  obtain ⟨c,hc⟩ := e.coincide_controlled
  obtain ⟨hi,hg⟩ := hc.generator t
  refine ⟨hi,hg.trans ?_⟩
  have heq : (fun ω => e.coincide (ω,empty) - e.coincide (empty,ω)) =ᵐ[clocks t]
      {ω | e.Merged ω}.indicator (fun _ => (1:ℝ)) := by
    filter_upwards [clocks_consistent t,finite_depth t] with ω hw hd
    rw [coincide_initial he hw hd,sub_zero]
    have := coincident_final (e := e) hw hd
    simp only [coincide,Set.indicator,Set.mem_ofPred_eq]
    split <;> split <;> tauto
  rw [integral_congr_ae heq,integral_indicator e.merged_measurable,setIntegral_const,smul_eq_mul,
    mul_one]
  rfl

end Experiment

end Response

end
end KPZ
