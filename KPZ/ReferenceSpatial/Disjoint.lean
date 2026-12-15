module

public import KPZ.ReferenceSpatial.Match
public import KPZ.Reference.Approximation
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set Intrinsic

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}

abbrev Site := ℤ × ℤ

def select {α : Type} (r : α → Site) (z : Environment) (i : α) :=
  z (r i).1 (r i).2

theorem select_law {α : Type} {r : α → Site} (hr : Function.Injective r) :
    MeasurePreserving (select r) field (Measure.infinitePi fun _ => expMeasure 1) := by
  have hi : MeasurePreserving (MeasurableEquiv.curry ℤ ℤ ℝ).symm
      field (Measure.infinitePi fun _ : Site => expMeasure 1) :=
    ⟨MeasurableEquiv.measurable _,Measure.infinitePi_map_curry_symm (fun _ _ => expMeasure 1)⟩
  have hj : MeasurePreserving (fun v : Site → ℝ => fun i => v (r i))
      (Measure.infinitePi fun _ => expMeasure 1) (Measure.infinitePi fun _ => expMeasure 1) :=
    ⟨Measurable.of_eval (fun i => measurable_pi_apply _),
      Measure.map_infinitePi_infinitePi_of_inj hr⟩
  exact hj.comp hi

variable {ι : Type} [Fintype ι] {D : ι → Set Site}

def strip (D : Set Site) (z : Environment) (p : D) := z p.val.1 p.val.2

def stripLaw (D : Set Site) := Measure.infinitePi fun _ : D => expMeasure 1

instance (D : Set Site) : IsProbabilityMeasure (stripLaw D) := by
  unfold stripLaw
  infer_instance

theorem strips_law (hd : Pairwise (fun i j => Disjoint (D i) (D j))) :
    MeasurePreserving (fun z i => strip (D i) z) field (Measure.pi fun i => stripLaw (D i)) := by
  let r : (Σ i, D i) → Site := fun p => p.2.val
  have hi : Function.Injective r := by
    rintro ⟨i,p⟩ ⟨j,q⟩ he
    change p.val = q.val at he
    have he' : i = j := by_contra fun hn => disjoint_left.mp (hd hn)
      p.property (he.symm ▸ q.property)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext he)
  have hj : MeasurePreserving (MeasurableEquiv.piCurry (fun i (p : D i) => ℝ))
      (Measure.infinitePi fun _ => expMeasure 1) (Measure.pi fun i => stripLaw (D i)) := by
    refine ⟨MeasurableEquiv.measurable _,?_⟩
    exact (Measure.infinitePi_map_piCurry (fun i (_ : D i) => expMeasure 1)).trans
      (Measure.infinitePi_eq_pi _)
  exact hj.comp (select_law hi)

abbrev Ensemble (ι : Type) := Realization × (ι → Realization)

theorem match_strips {γ : ProbabilityMeasure Realization} {n : ℕ}
    (h : MeasurePreserving (fun w : Realization => w.1 n) (γ : Measure Realization) field)
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) :
    ∃ P : ProbabilityMeasure (Ensemble ι),
      MeasurePreserving Prod.fst (P : Measure (Ensemble ι)) γ ∧
      MeasurePreserving Prod.snd (P : Measure (Ensemble ι))
        (Measure.pi fun _ => (γ : Measure Realization)) ∧
      ∀ᵐ w ∂(P : Measure (Ensemble ι)), ∀ i, ∀ p ∈ D i,
        w.1.1 n p.1 p.2 = (w.2 i).1 n p.1 p.2 := by
  let : StandardBorelSpace Realization := standardBorel_of_polish
  have hf := (strips_law hd).comp h
  have hg : MeasurePreserving (fun v : ι → Realization => fun i => strip (D i) ((v i).1 n))
      (Measure.pi fun _ => (γ : Measure Realization)) (Measure.pi fun i => stripLaw (D i)) :=
    measurePreserving_pi _ _ (f := fun i (v : Realization) => strip (D i) (v.1 n))
      (fun _ => (select_law Subtype.val_injective).comp h)
  obtain ⟨P,h₁,h₂,he⟩ := match_observations hf.measurable hg.measurable
    (hf.map_eq.trans hg.map_eq.symm)
  exact ⟨P,h₁,h₂,he.mono fun _ hw i p hp => congrFun (congrFun hw i) ⟨p,hp⟩⟩

end
end KPZ.ReferenceSpatial
