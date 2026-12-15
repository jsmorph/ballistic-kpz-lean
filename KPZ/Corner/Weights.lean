module

public import KPZ.Corner.Basic
public import KPZ.ReferenceSpatial.Disjoint
public import Mathlib.Probability.HasLaw

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Reference ReferenceSpatial LPPDifferentiability

def site (x : Cell) : Site := (x.1 + x.2 - 1,x.1)

theorem site_inj : Function.Injective site := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  simp only [site,Prod.mk.injEq] at he
  exact Prod.ext he.2 (show b = d by omega)

theorem weight_law (p : Site) :
    MeasurePreserving (fun z : Environment => z p.1 p.2) field (expMeasure 1) :=
  (measurePreserving_eval_infinitePi (fun _ : ℤ => expMeasure 1) p.2).comp
    (measurePreserving_eval_infinitePi (fun _ : ℤ => iid (expMeasure 1)) p.1)

theorem positive : ∀ᵐ z ∂field, ∀ i j, 0 < z i j := by
  have h : ∀ᵐ w ∂(expMeasure 1), (0 : ℝ) < w := by
    apply (mem_ae_iff_prob_eq_one measurableSet_Ioi).mpr
    rw [expMeasure_one_Ioi le_rfl,neg_zero,Real.exp_zero,ENNReal.ofReal_one]
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    (weight_law (i,j)).quasiMeasurePreserving.ae h

private theorem independent :
    iIndepFun (fun p : Site => fun z : Environment => z p.1 p.2) field := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun p => (weight_law p).measurable)]
  have he : (fun p : Site => field.map (fun z => z p.1 p.2)) =
      fun _ => expMeasure 1 := funext fun p => (weight_law p).map_eq
  rw [he]
  exact (select_law (r := id) Function.injective_id).map_eq

private def fill (p : Site) (v : {q : Site // q ≠ p} → ℝ) : Environment :=
  fun i j => if h : (i,j) = p then 1 else v ⟨(i,j),h⟩

theorem weight_independent {E : Type*} [MeasurableSpace E] (p : Site) {f : Environment → E}
    (hm : Measurable f)
    (hf : ∀ z z' : Environment, (∀ i j, 0 < z i j) → (∀ i j, 0 < z' i j) →
      (∀ q : Site, q ≠ p → z q.1 q.2 = z' q.1 q.2) → f z = f z') :
    IndepFun (fun z : Environment => z p.1 p.2) f field := by
  have hi := independent.indepFun_set {p} {q | q ≠ p} (by simp)
    (fun p => (weight_law p).measurable)
  have he : Measurable (fill p) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    unfold fill
    split <;> fun_prop
  apply (hi.comp (measurable_pi_apply ⟨p,rfl⟩) (hm.comp he)).congr EventuallyEq.rfl
  filter_upwards [positive] with z hz
  let v := fun q : {q : Site // q ≠ p} => z q.val.1 q.val.2
  refine hf (fill p v) z ?_ hz ?_
  · intro i j
    unfold fill
    split
    · exact zero_lt_one
    exact hz _ _
  · intro q hq
    simp [fill,hq,v]

end
end KPZ.Corner
