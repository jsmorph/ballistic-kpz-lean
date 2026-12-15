module

public import KPZ.Road.Bit

@[expose] public section

namespace KPZ.Sharp.Packing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road ProbabilityTheory

def coin (Λ : ℕ) (u : ℝ) := if u ≤ density Λ then true else false

theorem coin_measurable (Λ : ℕ) : Measurable (coin Λ) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem coin_prob (Λ : ℕ) : uniform.real {u | coin Λ u = true} = density Λ := by
  have he : {u | coin Λ u = true} = Set.Iic (density Λ) := by
    ext u; simp [coin]
  have hl : 0 ≤ density Λ := by rw [← bit_one Λ 0]; exact measureReal_nonneg
  have hu : density Λ ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  rw [he,uniform,measureReal_def,Measure.restrict_apply measurableSet_Iic]
  have ht : Set.Iic (density Λ) ∩ Set.Ioc 0 1 = Set.Ioc 0 (density Λ) := by
    ext t; simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_Ioc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hu⟩⟩
  rw [ht,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hl]

theorem coin_eq (Λ : ℕ) (p : Point) :
    uniform.map (coin Λ) = (world Λ).map (fun z => z p.1 p.2) := by
  have hm : Measurable (fun z : Environment => z p.1 p.2) := by fun_prop
  have h : (world Λ).real {z | z p.1 p.2 = true} = density Λ :=
    ((Road.bits_law Λ).measureReal_preimage ((measurableSet_singleton true).preimage hm).nullMeasurableSet).symm.trans
      (bit_one Λ p)
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (coin_measurable _) (measurableSet_singleton _),
    Measure.map_apply hm (measurableSet_singleton _)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  cases b
  · change uniform.real {u | coin Λ u = false} = (world Λ).real {z | z p.1 p.2 = false}
    rw [show {u | coin Λ u = false} = {u | coin Λ u = true}ᶜ by ext; simp,
      show {z : Environment | z p.1 p.2 = false} = {z | z p.1 p.2 = true}ᶜ by ext; simp,
      probReal_compl_eq_one_sub (show MeasurableSet {u | coin Λ u = true} from
        (measurableSet_singleton true).preimage (coin_measurable Λ)),
      probReal_compl_eq_one_sub (show MeasurableSet {z : Environment | z p.1 p.2 = true} from
        (measurableSet_singleton true).preimage hm),coin_prob,h]
  exact (coin_prob Λ).trans h.symm

def toss (Λ : ℕ) (y : Labels) : Environment := fun j x => coin Λ (y (j,x) 0)

theorem toss_law (Λ : ℕ) : MeasurePreserving (toss Λ) labels (world Λ) := by
  let f (p : Point) (y : Labels) := coin Λ (y p 0)
  have h (p : Point) : Measurable (f p) := (coin_measurable _).comp (by fun_prop)
  have hi : iIndepFun f labels :=
    (labels_independent.precomp (g := fun p : Point => (p,0)) (fun _ _ h => (Prod.mk.inj h).1)).comp
      (fun _ => coin Λ) (fun _ => coin_measurable _)
  let a := MeasurableEquiv.curry ℤ ℤ Bool
  have he : labels.map (fun y p => f p y) = (world Λ).map a.symm := by
    rw [hi.map_fun_eq_infinitePi_map h]
    have hx := (world_independent Λ).map_fun_eq_infinitePi_map (fun _ => by fun_prop)
    change (world Λ).map a.symm = _ at hx
    rw [hx]
    congr 1
    funext p
    have hp : MeasurePreserving (fun y : Labels => y p 0) labels uniform :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => uniform) 0).comp
        (measurePreserving_eval_infinitePi (fun _ : Point =>
          Measure.infinitePi (fun _ : ℕ => uniform)) p)
    change labels.map (coin Λ ∘ (fun y : Labels => y p 0)) = _
    rw [← Measure.map_map (coin_measurable _) hp.measurable,hp.map_eq,coin_eq Λ p]
  refine ⟨Measurable.of_eval fun j => Measurable.of_eval fun x => h (j,x),?_⟩
  change labels.map (a ∘ (fun y p => f p y)) = _
  rw [← Measure.map_map a.measurable (Measurable.of_eval h),he,
    Measure.map_map a.measurable a.symm.measurable,a.self_comp_symm,Measure.map_id]

end
end KPZ.Sharp.Packing
