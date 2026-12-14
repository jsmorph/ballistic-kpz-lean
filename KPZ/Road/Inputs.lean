module

public import KPZ.Road.Basic
public import KPZ.Penalty.Conditioning
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty ProbabilityTheory

abbrev Labels := Point → ℕ → ℝ
abbrev Inputs := Environment × Labels

def uniform : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance : IsProbabilityMeasure uniform := by
  constructor
  rw [uniform,Measure.restrict_apply_univ,Real.volume_Ioc]
  simp

def labels : Measure Labels :=
  Measure.infinitePi (fun _ : Point => Measure.infinitePi (fun _ : ℕ => uniform))

instance : IsProbabilityMeasure labels := by
  unfold labels
  infer_instance

def inputs (Λ : ℕ) : Measure Inputs := (world Λ).prod labels

instance (Λ : ℕ) : IsProbabilityMeasure (inputs Λ) := by
  unfold inputs
  infer_instance

theorem bits_law (Λ : ℕ) : MeasurePreserving Prod.fst (inputs Λ) (world Λ) :=
  measurePreserving_fst

theorem labels_law (Λ : ℕ) : MeasurePreserving Prod.snd (inputs Λ) labels :=
  measurePreserving_snd

theorem labels_independent :
    iIndepFun (fun a : Point × ℕ => fun y : Labels => y a.1 a.2) labels := by
  have h := iIndepFun_infinitePi
    (P := fun _ : Point => Measure.infinitePi (fun _ : ℕ => uniform))
    (X := fun _ y => y) (fun _ => measurable_id)
  apply iIndepFun_uncurry' (X := fun a i (y : Labels) => y a i) (by fun_prop) h
  intro a
  have he := measurePreserving_eval_infinitePi
    (fun _ : Point => Measure.infinitePi (fun _ : ℕ => uniform)) a
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
  change labels.map (Function.eval a) = _
  unfold labels
  rw [he.map_eq]
  congr 1
  funext i
  exact (Measure.infinitePi_map_eval (fun _ : ℕ => uniform) i).symm.trans
    (congrArg (fun μ => μ.map (Function.eval i)) he.map_eq.symm |>.trans
      (Measure.map_map (measurable_pi_apply i) he.measurable))

theorem labels_permute {f : Point → Point} (hf : Function.Injective f) :
    MeasurePreserving (fun y : Labels => y ∘ f) labels labels :=
  ⟨by unfold Function.comp; fun_prop,Measure.map_infinitePi_infinitePi_of_inj hf⟩

def shift (a : Point) (ω : Inputs) : Inputs :=
  (translate a ω.1,fun p => ω.2 (p+a))

def flip (ω : Inputs) : Inputs := (reflect ω.1,ω.2 ∘ mirror)

theorem shift_law (Λ : ℕ) (a : Point) : MeasurePreserving (shift a) (inputs Λ) (inputs Λ) :=
  (translate_law Λ a).prod (labels_permute (f := fun p => p+a) (by
    exact fun _ _ h => add_right_cancel h))

theorem flip_law (Λ : ℕ) : MeasurePreserving flip (inputs Λ) (inputs Λ) :=
  (reflect_law Λ).prod (labels_permute (f := mirror) (by
    rintro ⟨j,x⟩ ⟨k,y⟩ h
    simpa [mirror] using h))

@[simp] theorem shift_zero (ω : Inputs) : shift 0 ω = ω := by
  ext <;> simp [shift,translate,permuteWorld]

theorem shift_shift (a b : Point) (ω : Inputs) :
    shift a (shift b ω) = shift (a+b) ω := by
  ext <;> simp [shift,translate,permuteWorld,add_assoc]

@[simp] theorem flip_flip (ω : Inputs) : flip (flip ω) = ω := by
  ext <;> simp [flip,reflect,permuteWorld,mirror]

theorem flip_shift (a : Point) (ω : Inputs) :
    flip (shift a ω) = shift (mirror a) (flip ω) := by
  ext <;> simp [shift,translate,flip,reflect,permuteWorld,mirror]
    <;> rw [add_comm a.2]
  rfl

def Agree (ω ω' : Inputs) (p : Point) : Prop :=
  ω.1 p.1 p.2 = ω'.1 p.1 p.2 ∧ ω.2 p = ω'.2 p

theorem agree_shift (ω ω' : Inputs) (a p : Point) :
    Agree (shift a ω) (shift a ω') p ↔ Agree ω ω' (p+a) := Iff.rfl

theorem agree_flip (ω ω' : Inputs) (p : Point) :
    Agree (flip ω) (flip ω') p ↔ Agree ω ω' (mirror p) := Iff.rfl

end
end KPZ.Road
