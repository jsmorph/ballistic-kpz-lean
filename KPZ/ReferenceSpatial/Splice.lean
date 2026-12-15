module

public import KPZ.ReferenceSpatial.Terminal
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
open Response (walk)
variable {β : Rate}
open Comparison.Endpoint

def splice (t : ℕ) (z z' : Environment) : Environment :=
  fun i => if i < t then z i else z' (i-t)

def combine (t : ℕ) (v : State × Environment) : State :=
  (v.1.1,splice t v.2 v.1.2)

theorem splice_law (t : ℕ) :
    MeasurePreserving (fun v : Environment × Environment => splice t v.2 v.1)
      (field.prod field) field := by
  let r (i : ℤ) : Fin 2 × ℤ := if i < t then (1,i) else (0,i-t)
  have hi : Function.Injective r := by
    intro i j h
    unfold r at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  let μ := iid (expMeasure 1)
  have h₁ := (measurePreserving_finTwoArrow field).symm MeasurableEquiv.finTwoArrow
  rw [← Measure.infinitePi_eq_pi] at h₁
  have h₂ : MeasurePreserving (MeasurableEquiv.curry (Fin 2) ℤ Row).symm
      (Measure.infinitePi (fun _ => field))
      (Measure.infinitePi fun _ : Fin 2 × ℤ => μ) :=
    ⟨MeasurableEquiv.measurable _,Measure.infinitePi_map_curry_symm (fun _ _ => μ)⟩
  have h₃ : MeasurePreserving (fun z : Fin 2 × ℤ → Row => fun s => z (r s))
      (Measure.infinitePi fun _ => μ) field :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _,Measure.map_infinitePi_infinitePi_of_inj hi⟩
  convert h₃.comp (h₂.comp h₁) using 1
  funext v i
  by_cases h : i < t
  · change splice _ _ _ _ = (MeasurableEquiv.finTwoArrow.symm v) (r i).1 (r i).2
    rw [splice,ite_eq_left h,show r i = (1,i) from ite_eq_left h]
    rfl
  change splice _ _ _ _ = (MeasurableEquiv.finTwoArrow.symm v) (r i).1 (r i).2
  rw [splice,ite_eq_right h,show r i = (0,i-t) from ite_eq_right h]
  rfl

theorem combine_law (β : Rate) (t : ℕ) :
    MeasurePreserving (combine t) ((process β).prod field) (process β) :=
  ((MeasurePreserving.id (iid (stepLaw β))).prod (splice_law t)).comp
    (measurePreserving_prodAssoc _ _ _)

theorem point_prefix (z z' : Environment) (h : s ≤ t) (i j : ℤ) :
    Reference.point (splice t z z') i s j = Reference.point z i s j := by
  induction s generalizing j with
  | zero => simp [Reference.point]
  | succ s ih =>
    have hs : (s:ℤ) < t := by omega
    simp only [Reference.point,ih (by omega),show splice t z z' s = z (s:ℤ) from ite_eq_left hs]

theorem point_suffix (z z' : Environment) (s t : ℕ) (i j : ℤ) :
    Reference.point (delay s (splice s z z')) i t j = Reference.point z' i t j := by
  induction t generalizing j with
  | zero => simp [Reference.point]
  | succ t ih =>
    have hs : delay s (splice s z z') t = z' (t:ℤ) := by
      change splice s z z' ((s:ℤ)+t) = _
      rw [splice,ite_eq_right (by omega : ¬ (s:ℤ)+t<s),add_sub_cancel_left]
    simp only [Reference.point,ih,hs]

theorem splice_bound (w : State) (z : Environment)
    (h : i ≤ j) (h' : j ≤ i+s) (t : ℕ) :
    Reference.point z i s j + backValue t w j ≤ backValue (s+t) (combine s (w,z)) i := by
  obtain ⟨k,⟨ha,hb⟩,he⟩ := back_max w t j
  have hh := back_lower (m := s+t) (i := i) (combine s (w,z))
    (show k ∈ Icc i (i+↑(s+t:ℕ)) by rw [mem_Icc];omega)
  have hi := point_split_lower (splice s z w.2) h h' ha hb
  rw [point_prefix z _ le_rfl,point_suffix] at hi
  simp only [combine] at hh ⊢
  linarith only [he,hh,hi]

end
end KPZ.ReferenceSpatial
