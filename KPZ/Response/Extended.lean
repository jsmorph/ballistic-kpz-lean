module

public import KPZ.ScoreIntegrability
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Order.Hom.WithTopBot

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open scoped OrderDual

scoped instance : MeasurableSpace (WithBot ℝ) := borel _
scoped instance : BorelSpace (WithBot ℝ) := ⟨rfl⟩

scoped instance : SecondCountableTopology (WithBot ℝ) :=
  (WithBot.toDualTopEquiv (α := ℝᵒᵈ)).toHomeomorph.secondCountableTopology

@[fun_prop] theorem measurable_bot_coe : Measurable (fun a : ℝ => (a : WithBot ℝ)) :=
  WithBot.coe_mono.measurable

@[fun_prop] theorem measurable_unbotD (d : ℝ) : Measurable (WithBot.unbotD d) := by
  apply measurable_of_Ioi
  intro x
  have he : WithBot.unbotD d ⁻¹' Set.Ioi x =
      Set.Ioi (x : WithBot ℝ) ∪ {y | y = ⊥ ∧ x < d} := by
    ext y
    cases y using WithBot.recBotCoe <;> simp
  rw [he]
  exact measurableSet_Ioi.union ((measurableSet_singleton _).inter (MeasurableSet.const _))

scoped instance : MeasurableAdd₂ (WithBot ℝ) := by
  constructor
  let F := fun p : WithBot ℝ × WithBot ℝ =>
    if p.1 = ⊥ ∨ p.2 = ⊥ then (⊥ : WithBot ℝ)
    else ↑(p.1.unbotD 0 + p.2.unbotD 0)
  have he : (fun p : WithBot ℝ × WithBot ℝ => p.1 + p.2) = F := by
    funext ⟨a,b⟩
    cases a using WithBot.recBotCoe <;> cases b using WithBot.recBotCoe <;>
      simp [F]
  rw [he]
  unfold F
  apply Measurable.ite _ measurable_const
  · exact measurable_bot_coe.comp (((measurable_unbotD _).comp measurable_fst).add
      ((measurable_unbotD _).comp measurable_snd))
  · exact ((measurableSet_singleton _).preimage measurable_fst).union
      ((measurableSet_singleton _).preimage measurable_snd)

def extended (x y : ℤ) (ω : Slice) : WithBot ℝ :=
  (passageScore x y ω).map (Nat.cast : ℕ → ℝ)

@[fun_prop] theorem measurable_extended (x y : ℤ) : Measurable (extended x y) := by
  let : MeasurableSpace (WithBot ℕ) := ⊤
  have h : Measurable (passageScore x y) := by
    apply measurable_to_countable'
    intro u
    cases u using WithBot.recBotCoe with
    | bot => exact measurable_unreachable x y
    | coe k => exact passageScore_measurable x y k
  exact (measurable_from_top (f := WithBot.map (Nat.cast : ℕ → ℝ))).comp h

theorem extended_coe {x y : ℤ} {ω : Slice} {a : ℝ} :
    extended x y ω = ↑a ↔ ∃ k : ℕ, passageScore x y ω = ↑k ∧ (k:ℝ) = a := by
  unfold extended
  cases passageScore x y ω using WithBot.recBotCoe with
  | bot => simp
  | coe n =>
    rw [WithBot.map_coe,WithBot.coe_eq_coe]
    exact ⟨fun h => ⟨n,rfl,h⟩,fun ⟨k,h,e⟩ => (WithBot.coe_eq_coe.mp h).symm ▸ e⟩

@[simp] theorem extended_bot {x y : ℤ} {ω : Slice} :
    extended x y ω = ⊥ ↔ passageScore x y ω = ⊥ := by
  unfold extended
  cases passageScore x y ω using WithBot.recBotCoe <;> simp

theorem extended_eq {x y : ℤ} {ω : Slice} {k : ℕ} (hk : passageScore x y ω = ↑k) :
    extended x y ω = ↑(k:ℝ) := extended_coe.mpr ⟨k,hk,rfl⟩

end Response

end
end KPZ
