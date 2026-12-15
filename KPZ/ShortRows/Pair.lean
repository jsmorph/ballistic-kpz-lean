module

public import KPZ.ShortRows.Random

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates

def pick {α : Type} (b : Bool) (p : α × α) := if b then p.2 else p.1

theorem pick_law {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (b : Bool) : MeasurePreserving (pick b) (μ.prod μ) μ := by
  cases b
  · exact measurePreserving_fst
  · exact measurePreserving_snd

theorem pick_same {y z : Pair} {R : Set Tile} (h : Same R y z) (b : Bool) :
    Set.EqOn (pick b y) (pick b z) R := by
  cases b
  · exact h.1
  · exact h.2

def assignment (W : Set Tile) (b c : Bool) (y : Pair) := fill W (pick b y) (pick c y)

@[simp] theorem assignment_self (W : Set Tile) (b : Bool) (y : Pair) :
    assignment W b b y = pick b y := by
  funext q; by_cases h : q ∈ W <;> simp [assignment,h]

theorem assignment_law (W : Set Tile) (b c : Bool) :
    MeasurePreserving (assignment W b c) freshLaw law := by
  by_cases h : b = c
  · subst c; rw [show assignment W b b = pick b from funext (assignment_self _ _)]
    exact pick_law _
  · cases b <;> cases c
    · contradiction
    · exact measurePreserving_fst.comp (swap_law W)
    · exact measurePreserving_snd.comp (swap_law W)
    · contradiction

theorem assignment_same {y z : Pair} {R : Set Tile} (h : Same R y z) (W : Set Tile)
    (b c : Bool) : Set.EqOn (assignment W b c y) (assignment W b c z) R := by
  intro q hq
  unfold assignment
  by_cases hw : q ∈ W
  · rw [fill_inside hw,fill_inside hw,pick_same h c hq]
  · rw [fill_outside hw,fill_outside hw,pick_same h b hq]

namespace Sampler

variable {C : ℝ} {J : Type} [Fintype J] {ops : J → Operation C}
  (a : Sampler ops Finset.univ) {R U : Set Tile}

abbrev Plans (J : Type) := Finset J × Finset J

def joint (I : Plans J) (p : Pair × a.X × a.X) : Pair :=
  (a.apply I.1 (p.1.1,p.2.1),a.apply I.2 (p.1.2,p.2.2))

theorem pick_joint (I : Plans J) (y : Pair) (t : a.X × a.X) (b : Bool) :
    pick b (a.joint I (y,t)) = a.apply (pick b I) (pick b y,pick b t) := by
  cases b <;> rfl

theorem joint_measurable (I : Plans J) : Measurable (a.joint I) :=
  ((a.measurable I.1).prodMap (a.measurable I.2)).comp
    (exchange_products law law a.μ a.μ).measurable

theorem joint_density (I : Plans J) :
    (freshLaw.prod (a.μ.prod a.μ)).map (a.joint I) ≤
      ENNReal.ofReal ((C^Fintype.card J)^2) • freshLaw := by
  have he := exchange_products law law a.μ a.μ
  have h := Measure.prod_mono (a.density I.1) (a.density I.2)
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    Finset.card_univ,Measure.map_prod_map _ _ (a.measurable _) (a.measurable _),
    ← he.map_eq,Measure.map_map ((a.measurable _).prodMap (a.measurable _)) he.measurable] at h
  refine h.trans (Measure.le_iff'.mpr fun E => mul_le_mul_left ?_ _)
  rw [sq]
  rcases le_total (0:ℝ) (C^Fintype.card J) with hc|hc
  · exact (ENNReal.ofReal_mul hc).ge
  · rw [ENNReal.ofReal_of_nonpos hc,zero_mul]
    exact zero_le

theorem joint_quasi (I : Plans J) :
    QuasiMeasurePreserving (a.joint I) (freshLaw.prod (a.μ.prod a.μ)) freshLaw :=
  ⟨(a.joint_measurable I).aemeasurable,
    (Measure.absolutelyContinuous_of_le (a.joint_density I)).trans Measure.smul_absolutelyContinuous⟩

def modify (hU : ∀ j, (ops j).region ⊆ U) (hu : U ⊆ R)
    {D : ℝ} (hd : (C^Fintype.card J)^2 ≤ D) : Modification R U D where
  space := (a.X × a.X) × Plans J
  ν := (a.μ.prod a.μ).prod (Random.uniform _)
  act := Random.mix a.joint
  measurable := Random.measurable _ a.joint_measurable
  density := (Random.density _ a.joint_measurable a.joint_density).trans (increase hd)
  support y z := by
    exact ⟨fun i hi => a.support z.2.1 y.1 z.1.1 i (fun j _ _ h => hi (hU j h)),
      fun i hi => a.support z.2.2 y.2 z.1.2 i (fun j _ _ h => hi (hU j h))⟩
  reads y z h t := by
    have hr := a.reads R (fun j _ => (hU j).trans hu)
    exact ⟨hr t.2.1 h.1 t.1.1,hr t.2.2 h.2 t.1.2⟩

end Sampler

end
end KPZ.ShortRows
