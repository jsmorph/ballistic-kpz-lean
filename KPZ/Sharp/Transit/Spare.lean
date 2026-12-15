module

public import KPZ.Sharp.Transit.Check

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}
  {A B H : ℝ}

open ProbabilityTheory

def spare (c : Setup) (u : Fin g.rows) (ω : Inputs) :=
  ∑ i ∈ Finset.range 19872, ordinary c u true (later c i (later c 64 ω))

def replacement (c : Setup) (u : Fin g.rows) (H : ℝ) (ω : Inputs) :=
  255*H + spare c u (viewAt c u true ω)

def replacementBound (H : ℝ) := 255*H + 19872*costBound

theorem spare_small (c : Setup) (u : Fin g.rows) :
    Small c.Λ (spare c u) (19872*costBound) := by
  have h := Small.sum (Finset.range 19872)
    (fun i ω => ordinary c u true (later c i (later c 64 ω)))
    (fun i _ => small_later (small_later (ordinary_small c u true) i) 64)
  rw [Finset.card_range,Nat.cast_ofNat] at h
  exact h

theorem replacement_nonneg (c : Setup) (u : Fin g.rows) (h : 0 ≤ H) (ω : Inputs) :
    0 ≤ replacement c u H ω :=
  add_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => ordinary_nonneg _ _ _ _))

theorem replacement_small (c : Setup) (u : Fin g.rows) (h : 0 ≤ H) :
    Small c.Λ (replacement c u H) (replacementBound H) := by
  have ht : Small c.Λ (fun _ => 255*H) (255*H) :=
    ⟨⟨measurable_const,integrable_const _⟩,by simp [abs_of_nonneg h]⟩
  exact ht.add (sample_small (spare_small c u) g (height u true) true)

theorem replacement_independent (c : Setup) (u : Fin g.rows) (H : ℝ) :
    IndepFun (fun ω => chargeBound c u false (later c 8000 ω)) (replacement c u H)
      (inputs c.Λ) := by
  have hi : IndepFun (viewAt c u false) (viewAt c u true) (inputs c.Λ) := by
    rw [viewAt,viewAt,height_false,height_true]
    exact sample_independent _ _ _
  have hf : Measurable (fun ω => ordinary c u false (later c 8000 ω)) :=
    (ordinary_small c u false).meas.comp (later_law _ _).measurable
  have hg : Measurable (fun ω => 255*H+spare c u ω) :=
    measurable_const.add (spare_small c u).meas
  simp only [chargeBound,viewAt_later]
  unfold replacement
  simpa only [Function.comp_def] using hi.comp hf hg

theorem spare_eq (c : Setup) (u : Fin g.rows) (ω : Inputs) :
    spare c u (viewAt c u true ω) =
      ∑ i ∈ Finset.range 19872, chargeBound c u true (later c i (later c 64 ω)) := by
  simp only [spare,chargeBound,viewAt_later]

theorem spare_run (hg : FrameAt g c) (u : Fin g.rows) (ω : Inputs) :
    Spend g c (Choice.center u) ω (slotMark c (observed hg u true) 64 ω)
      (slotMark c (observed hg u true) 19936 ω) (spare c u (viewAt c u true ω)) := by
  rw [spare_eq]
  have h := Spend.chain (g := g) (c := c) (b := Choice.center u) (m := observed hg u true)
    (ω := later c 64 ω) (K := chargeBound c u true) 19872
    (fun _ _ => observed_spend hg u true _) (observed_spend hg u true _).starts
  exact h.move

end
end KPZ.Sharp.Transit
