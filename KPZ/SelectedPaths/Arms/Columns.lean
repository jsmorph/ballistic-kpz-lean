module

public import KPZ.SelectedPaths.Arms.Mixture

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Hull Lower Sharp

noncomputable section

open Panels

open ProbabilityTheory

variable {g : Grid} {c : Setup} {ι : Type*} {I : ι → ℤ}

def tube (g : Grid) (c : Setup) (i : ℤ) := ⋃ k : ℤ, neighborhood g c i k

theorem tubes_disjoint (g : Grid) (c : Setup) {i j : ℤ} (hd : 2000 < |i-j|) :
    Disjoint (tube g c i) (tube g c j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨k,hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨l,hy⟩ := Set.mem_iUnion.mp hy
  have h₀ : 2000 < |(i:ℝ)-j| := by exact_mod_cast hd
  have hm := mul_lt_mul_of_pos_left h₀ g.remaining
  rw [← abs_of_pos g.remaining,← abs_mul,abs_of_pos g.remaining,mul_sub] at hm
  have h₁ := abs_le.mp hx.1
  have h₂ := abs_le.mp hx.2
  have h₃ := abs_le.mp hy.1
  have h₄ := abs_le.mp hy.2
  unfold levelTime at h₁ h₃
  rcases lt_abs.mp hm with h|h <;> linarith only [h,h₁,h₂,h₃,h₄,g.s_le]

def fixedColumn (c : Setup) (i : ℤ) (p : Phases g) (ω : Inputs) (k : ℤ) :=
  costAt c i k (relative g k p.1,relative g k p.2) ω

theorem fixedColumn_uses (hg : FrameAt g c) (hp : Passable g c) (i : ℤ) (p : Phases g) :
    Uses (tube g c i) (fixedColumn c i p) := by
  intro ω η he
  exact funext fun k => costAt_uses hg hp i k (relative g k p.1,relative g k p.2) ω η
    (fun x hx => he x (Set.mem_iUnion.mpr ⟨k,hx⟩))

theorem fixedColumn_measurable (hg : FrameAt g c) (hp : Passable g c) (i : ℤ) (p : Phases g) :
    Measurable (fixedColumn c i p) :=
  Measurable.of_eval fun k => costAt_measurable hg hp i k (relative g k p.1,relative g k p.2)

theorem independent_columns (hg : FrameAt g c) (hp : Passable g c)
    (hd : Pairwise fun i j => 2000 < |I i-I j|) :
    iIndepFun (fun i ξ k => crossing c (I i) k ξ) (law g c.Λ) := by
  have hm (p : ι → Phases g) :
      iIndepFun (fun i => fixedColumn c (I i) (p i)) (inputs c.Λ) :=
    Uses.iIndep (fun i => fixedColumn_uses hg hp (I i) (p i))
      (fun i => fixedColumn_measurable hg hp (I i) (p i))
      (fun _ _ hij => tubes_disjoint g c (hd hij)) c.Λ
  exact mixture (Y := fun i => fixedColumn c (I i))
    (z := fun i (θ : ℤ → Fin g.rows) => (θ (I i),θ (I i+1)))
    (ν := phases g) (μ := inputs c.Λ)
    (fun i => (measurable_pi_apply _).prodMk (measurable_pi_apply _))
    (phase_pairs g hd) (fun i => fixedColumn_measurable hg hp (I i)) hm

end
end KPZ.SelectedPaths.Arms
