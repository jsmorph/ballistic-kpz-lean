module

public import KPZ.ReferenceShape.Terminal
public import KPZ.ReferenceSpatial.Monge

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}

theorem transport (w : State) (hi : i ∈ Icc (j-m) j) (hk : k ∈ Icc (0:ℤ) (0+m))
    (hh : backValue m w 0 = endReward w.1 k + Reference.point w.2 0 m k)
    (hs : 0 ≤ i ∧ j ≤ k ∨ i ≤ 0 ∧ k ≤ j) :
    Reference.point w.2 i m j - (backValue m w i - backValue m w 0) ≤
      Reference.point w.2 0 m j := by
  rw [mem_Icc] at hi hk
  have hb := back_lower (i := i) (m := m) (k := k) w (by rw [mem_Icc]; omega)
  rcases hs with ⟨hl,hr⟩|⟨hl,hr⟩
  · linarith only [hb,hh,ReferenceSpatial.monge (m := m) w.2 hl hi.2 hr hk.2]
  linarith only [hb,hh,ReferenceSpatial.monge (m := m) w.2 hl hk.1 hr (by omega)]

namespace Tilt

variable (T : Tilt m j)

theorem point_lower :
    Except field (21*T.error) (fun z =>
      T.center - 3000010*T.budget ≤ Reference.point z 0 m j) := by
  refine second (μ := iid (stepLaw T.rate)) ?_
  have h := T.terminal.and ((T.right_witness.and T.left_witness).pull measurePreserving_snd)
  refine (h.mono (by linarith)).imp ?_
  rintro w ⟨⟨ha,hb⟩,hl,hr⟩
  obtain ⟨k,hk,he⟩ := back_max w m 0
  rcases le_total j k with hj|hj
  · obtain ⟨i,hi,hs,hh⟩ := hl
    apply le_trans _ (transport w hi hk he (Or.inl ⟨hs,hj⟩))
    linarith only [ha i hs,hh,T.budget_nonneg]
  obtain ⟨i,hi,hs,hh⟩ := hr
  apply le_trans _ (transport w hi hk he (Or.inr ⟨hs,hj⟩))
  linarith only [hb i hs,hh,T.budget_nonneg]

theorem point_upper :
    Except field (2*T.error) (fun z =>
      Reference.point z 0 m j ≤ T.center + 64*T.budget) := by
  refine second (μ := iid (stepLaw T.rate)) (T.central.imp ?_)
  intro w hw
  have h := T.toDirection.endpoints
  have he := initial_bound (i := 0) (m := m) (j := j) w (by rw [mem_Icc]; omega)
  simpa using he.trans hw.le

theorem point :
    Except field (24*T.error) (fun z =>
      T.center - 3000010*T.budget ≤ Reference.point z 0 m j ∧
      Reference.point z 0 m j ≤ T.center + 64*T.budget) :=
  (T.point_lower.and T.point_upper).mono (by linarith only [T.error_pos])

end Tilt

end
end KPZ.ReferenceShape
