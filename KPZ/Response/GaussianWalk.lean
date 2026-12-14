module

public import KPZ.Response.Evolution
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory

/-- The coordinates of a sample are the increments on `(i-1,i]`. -/
def walkLaw (V : ℝ≥0) : Measure Heights :=
  Measure.infinitePi fun _ : ℤ => gaussianReal 0 V

instance (V : ℝ≥0) : IsProbabilityMeasure (walkLaw V) := by
  unfold walkLaw
  infer_instance

def walk (i : ℤ) (x : Heights) : ℝ :=
  (∑ j ∈ Finset.Ioc 0 i, x j) - ∑ j ∈ Finset.Ioc i 0, x j

@[simp] theorem walk_zero (x : Heights) : walk 0 x = 0 := sub_self _

@[fun_prop] theorem measurable_walk (i : ℤ) : Measurable (walk i) := by
  unfold walk
  fun_prop

private theorem sum_Ioc {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k) (x : Heights) :
    (∑ a ∈ Finset.Ioc i j, x a) + (∑ a ∈ Finset.Ioc j k, x a) =
      ∑ a ∈ Finset.Ioc i k, x a := by
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hij hjk,Finset.sum_union]
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    (not_lt.mpr (Finset.mem_Ioc.mp hi).2) (Finset.mem_Ioc.mp hj).1

theorem walk_sub {i j : ℤ} (hij : i ≤ j) (x : Heights) :
    walk j x - walk i x = ∑ a ∈ Finset.Ioc i j, x a := by
  rcases le_total 0 i with hi|hi
  · simp only [walk,Finset.Ioc_eq_empty_of_le hi,Finset.Ioc_eq_empty_of_le (hi.trans hij),
      Finset.sum_empty,sub_zero,← sum_Ioc hi hij]
    abel
  rcases le_total j 0 with hj|hj
  · simp only [walk,Finset.Ioc_eq_empty_of_le hj,Finset.Ioc_eq_empty_of_le (hij.trans hj),
      Finset.sum_empty,← sum_Ioc hij hj]
    abel
  · simp only [walk,Finset.Ioc_eq_empty_of_le hi,Finset.Ioc_eq_empty_of_le hj,
      Finset.sum_empty,← sum_Ioc hi hj]
    abel

def translate (a : ℤ) (x : Heights) (i : ℤ) := x (i+a)

theorem translate_law (V : ℝ≥0) (a : ℤ) :
    MeasurePreserving (translate a) (walkLaw V) (walkLaw V) :=
  ⟨by unfold translate; fun_prop,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => gaussianReal 0 V)
      (Equiv.addRight a).injective⟩

theorem walk_translate (a : ℤ) (x : Heights) (i : ℤ) :
    walk i (translate a x) = walk (i+a) x - walk a x := by
  have hs (j k : ℤ) : (∑ b ∈ Finset.Ioc j k, translate a x b) =
      ∑ b ∈ Finset.Ioc (j+a) (k+a), x b := by
    have he : (Finset.Ioc j k).map (Equiv.addRight a).toEmbedding =
        Finset.Ioc (j+a) (k+a) := by
      ext b
      simp [Finset.mem_map_equiv]
    rw [← he,Finset.sum_map]
    rfl
  rcases le_total 0 i with hi|hi
  · rw [walk,Finset.Ioc_eq_empty_of_le hi,Finset.sum_empty,sub_zero,hs,zero_add,
      walk_sub (by omega : a ≤ i+a)]
  · rw [walk,Finset.Ioc_eq_empty_of_le hi,Finset.sum_empty,hs,zero_add,zero_sub,
      ← walk_sub (by omega : i+a ≤ a),neg_sub]

theorem walk_independent (V : ℝ≥0) :
    iIndepFun (fun i : ℤ => fun x : Heights => x i) (walkLaw V) :=
  iIndepFun_infinitePi (P := fun _ : ℤ => gaussianReal 0 V) (X := fun _ x => x)
    (fun _ => measurable_id)

theorem sum_walkLaw (V : ℝ≥0) (S : Finset ℤ) :
    MeasurePreserving (fun x : Heights => ∑ j ∈ S, x j) (walkLaw V)
      (gaussianReal 0 (S.card * V)) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by fun_prop,?_⟩
    simp [Measure.map_const,gaussianReal_zero_var]
  | @insert i S hi ih =>
    have hx : MeasurePreserving (fun x : Heights => x i) (walkLaw V) (gaussianReal 0 V) :=
      measurePreserving_eval_infinitePi (fun _ : ℤ => gaussianReal 0 V) i
    have hi' := (walk_independent V).indepFun_finsetSum_of_notMem (fun j => measurable_pi_apply j) hi
    have eq : (∑ j ∈ S, fun x : Heights => x j) = fun x => ∑ j ∈ S, x j := by
      funext x
      rw [Finset.sum_apply]
    rw [eq] at hi'
    have he := gaussianReal_add_gaussianReal_of_indepFun hi'.symm hx.hasLaw ih.hasLaw
    refine ⟨by fun_prop,?_⟩
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add_one,add_mul,
      one_mul,add_comm ((S.card : ℝ≥0)*V) V]
    simpa only [Pi.add_def,zero_add] using he

theorem walk_sub_law (V : ℝ≥0) {i j : ℤ} (h : i ≤ j) :
    MeasurePreserving (walk j - walk i) (walkLaw V)
      (gaussianReal 0 ((j-i).toNat * V)) := by
  have he : walk j - walk i = fun x => ∑ a ∈ Finset.Ioc i j, x a := funext (walk_sub h)
  rw [he,← Int.card_Ioc]
  exact sum_walkLaw V _

theorem walk_law (V : ℝ≥0) (i : ℤ) :
    MeasurePreserving (walk i) (walkLaw V) (gaussianReal 0 (i.natAbs * V)) := by
  rcases le_total 0 i with hi|hi
  · have he : walk i - walk 0 = walk i := by ext x; simp
    have hn : (i-0).toNat = i.natAbs := by omega
    simpa only [he,hn] using walk_sub_law V hi
  · have hn : (0-i).toNat = i.natAbs := by omega
    have h : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 (i.natAbs * V))
        (gaussianReal 0 (i.natAbs * V)) := ⟨by fun_prop,by rw [gaussianReal_map_neg,neg_zero]⟩
    have hl := walk_sub_law V hi
    rw [hn] at hl
    have he : (fun x : ℝ => -x) ∘ (walk 0 - walk i) = walk i := by ext x; simp
    simpa only [he] using h.comp hl

theorem walk_mean (V : ℝ≥0) (i : ℤ) : (∫ x, walk i x ∂walkLaw V) = 0 :=
  (integral_preserving (walk_law V i) measurable_id).trans integral_id_gaussianReal

def endpointGap {Ω : Type*} (F : ℤ → Ω → ℝ) (R : ℕ) := F R - F (-R)

theorem endpointGap_law (V : ℝ≥0) (R : ℕ) :
    MeasurePreserving (endpointGap walk R) (walkLaw V)
      (gaussianReal 0 (2*R*V)) := by
  have hn : ((R : ℤ) - -R).toNat = 2*R := by omega
  simpa only [endpointGap,hn,Nat.cast_mul,Nat.cast_ofNat] using
    walk_sub_law V (by omega : -(R : ℤ) ≤ R)

theorem endpointGap_mean (V : ℝ≥0) (R : ℕ) :
    (∫ x, endpointGap walk R x ∂walkLaw V) = 0 :=
  (integral_preserving (endpointGap_law V R) measurable_id).trans integral_id_gaussianReal

end Response

end
end KPZ
