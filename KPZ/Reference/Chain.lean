module

public import KPZ.Reference.Layer

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

abbrev Environment := ℤ → Row
abbrev State := Row × Environment
abbrev Outside := {i : ℤ // i ≠ 0} → Row

def field : Measure Environment := iid (iid (expMeasure 1))

instance : IsProbabilityMeasure field := by unfold field; infer_instance

def process (a : Rate) : Measure State := (iid (stepLaw a)).prod field

instance (a : Rate) : IsProbabilityMeasure (process a) := by unfold process; infer_instance

def separate : Environment ≃ᵐ Row × Outside where
  toFun z := (z 0,fun i => z i.val)
  invFun w := fun i => if h : i = 0 then w.1 else w.2 ⟨i,h⟩
  left_inv z := by
    funext i
    by_cases h : i = 0 <;> simp [h]
  right_inv w := by
    apply Prod.ext
    · rfl
    funext i
    simp [i.property]
  measurable_toFun := (measurable_pi_apply _).prodMk
    (Measurable.of_eval fun i => measurable_pi_apply _)
  measurable_invFun := by
    change Measurable (fun w : Row × Outside => fun i : ℤ =>
      if h : i = 0 then w.1 else w.2 ⟨i,h⟩)
    apply Measurable.of_eval
    intro i
    by_cases h : i = 0
    · simp only [dite_eq_left h]
      exact measurable_fst
    simp only [dite_eq_right h]
    fun_prop

def outside : Measure Outside := field.map fun z i => z i.val

instance : IsProbabilityMeasure outside := by
  have h : Measurable (fun z : Environment => fun i : {i : ℤ // i ≠ 0} => z i.val) := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance

theorem separate_law : MeasurePreserving separate field ((iid (expMeasure 1)).prod outside) := by
  have hi := (iIndepFun_infinitePi (P := fun _ : ℤ => iid (expMeasure 1))
    (X := fun _ x => x) (fun _ => measurable_id)).indepFun_set {0} {i | i ≠ 0}
      (by simp) (fun i => measurable_pi_apply i)
  have h : IndepFun (fun z : Environment => z 0) (fun z (i : {i : ℤ // i ≠ 0}) => z i.val) field :=
    hi.comp (measurable_pi_apply (⟨0,rfl⟩ : ({0} : Set ℤ))) measurable_id
  refine ⟨separate.measurable,?_⟩
  have he := h.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    (Measurable.of_eval fun i => measurable_pi_apply _).aemeasurable
  have hm : field.map (fun z => z 0) = iid (expMeasure 1) :=
    Measure.infinitePi_map_eval (fun _ : ℤ => iid (expMeasure 1)) 0
  rw [hm] at he
  exact he

def extract : State ≃ᵐ Rows × Outside :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Row) separate).trans
    MeasurableEquiv.prodAssoc.symm

theorem extract_law (a : Rate) :
    MeasurePreserving extract (process a) ((law a).prod outside) :=
  ((measurePreserving_prodAssoc (iid (stepLaw a)) (iid (expMeasure 1)) outside).symm
    MeasurableEquiv.prodAssoc).comp ((MeasurePreserving.id _).prod separate_law)

def update (w : State) : State :=
  extract.symm (swapLayer (extract w).1,(extract w).2)

theorem update_law (a : Rate) : MeasurePreserving update (process a) (process a) :=
  ((extract_law a).symm extract).comp
    (((swap_law a).prod (MeasurePreserving.id outside)).comp (extract_law a))

def tick (w : State) : State := ((update w).1,fun i => (update w).2 (i+1))

theorem tick_law (a : Rate) : MeasurePreserving tick (process a) (process a) := by
  have hs : MeasurePreserving (fun z : Environment => fun i => z (i+1)) field field :=
    ⟨by fun_prop,Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℤ => iid (expMeasure 1)) (Equiv.addRight 1).injective⟩
  exact ((MeasurePreserving.id _).prod hs).comp (update_law a)

theorem tick_gradient (w : State) : (tick w).1 = (swapLayer (w.1,w.2 0)).1 := rfl

theorem tick_reverse (w : State) : (tick w).2 (-1) = (swapLayer (w.1,w.2 0)).2 := by
  change (update w).2 (-1+1) = _
  rw [neg_add_cancel]
  rfl

theorem tick_other (w : State) {i : ℤ} (hi : i ≠ -1) : (tick w).2 i = w.2 (i+1) := by
  change (if i+1 = 0 then (swapLayer (w.1,w.2 0)).2 else w.2 (i+1)) = _
  rw [ite_eq_right (by omega : i+1 ≠ 0)]

end
end KPZ.Reference
