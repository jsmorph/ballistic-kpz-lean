module

public import KPZ.Jump.Move.Laws

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

abbrev Copies := Family (Fin 2)
abbrev Coupling := Line × Copies

def original (w : Coupling) : Pair := (w.1,w.2.1)
def resampled (w : Coupling) : Pair × Passage := ((w.1,w.2.2 1),w.2.2 0)

theorem original_law {P : ProbabilityMeasure Copies}
    (h : MeasurePreserving Prod.fst (P : Measure Copies) ν) (σ : LineLaw) :
    MeasurePreserving original (σ.prod P : Measure Coupling) (σ.prod ν) :=
  (MeasurePreserving.id _).prod h

theorem resampled_law {P : ProbabilityMeasure Copies}
    (h : MeasurePreserving Prod.snd (P : Measure Copies) (Measure.pi fun _ => (ν : Measure Passage)))
    (σ : LineLaw) :
    MeasurePreserving resampled (σ.prod P : Measure Coupling) ((σ.prod ν).prod ν) := by
  have hi : MeasurePreserving (fun w : Copies => (w.2 0,w.2 1)) (P : Measure Copies)
      ((ν : Measure Passage).prod ν) := (measurePreserving_piFinTwo _).comp h
  exact (Flat.group_last _ _ _).comp ((MeasurePreserving.id _).prod hi)

def Coupled (τ : Time) (d a b c e : ℝ) (w : Coupling) :=
  (∀ y ∈ Icc a b, Profiles.evolve τ (original w) y =
    localOutput τ (a-d) (b+d) (w.1,w.2.2 0) y) ∧
  ∀ y ∈ Icc c e, Profiles.evolve τ (original w) y = Profiles.evolve τ (resampled w).1 y

theorem coupling (h : Uniform σ ν τ d δ K)
    {P : ProbabilityMeasure Copies}
    (hP : MeasurePreserving Prod.snd (P : Measure Copies)
      (Measure.pi fun _ => (ν : Measure Passage)))
    (he : Except (σ.prod P : Measure Coupling) ε (fun w =>
      ∀ i : Fin 2, ∀ y ∈ Icc (![a,c] i) (![b,e] i),
        Profiles.evolve τ (original w) y =
          localOutput τ (![a,c] i - d) (![b,e] i + d) (w.1,w.2.2 i) y)) :
    Except (σ.prod P : Measure Coupling) (ε + 2*δ^2) (Coupled τ d a b c e) := by
  have hr : MeasurePreserving (fun w => (resampled w).1) (σ.prod P : Measure Coupling) (σ.prod ν) :=
    measurePreserving_fst.comp (resampled_law hP σ)
  refine (he.and ((h.window (sub_sub_cancel c d) e).pull hr)).imp (fun w hw =>
    ⟨hw.1 0,fun y hy => ?_⟩)
  exact (hw.1 1 _ hy).trans (hw.2.2 y hy).symm

def Paired (σ : LineLaw) (ν : FieldLaw) (τ : Time) (d a b c e ε : ℝ) :=
  ∃ P : ProbabilityMeasure Copies,
    MeasurePreserving original (σ.prod P : Measure Coupling) (σ.prod ν) ∧
    MeasurePreserving resampled (σ.prod P : Measure Coupling) ((σ.prod ν).prod ν) ∧
    Except (σ.prod P : Measure Coupling) ε (Coupled τ d a b c e)

private theorem separated (he : Disjoint (Icc (a-d) (b+d)) (Icc (c-d) (e+d)))
    (hd : R*canonicalWidth τ = d) : Separated τ R ![a,c] ![b,e] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [enlarged,hd] at hij ⊢
  · exact he
  exact he.symm

theorem pairing_of_bound (h : Uniform σ ν τ d δ K)
    (hab : a ≤ b) (hce : c ≤ e)
    (he : Disjoint (Icc (a-d) (b+d)) (Icc (c-d) (e+d)))
    (hb : b ≤ a + M*canonicalWidth τ) (hc : e ≤ c + M*canonicalWidth τ)
    (hd : R*canonicalWidth τ = d)
    (hp : ∀ (a b : Fin 2 → ℝ), (∀ i, a i ≤ b i) → (∀ i, b i ≤ a i + M*canonicalWidth τ) →
      Separated τ R a b → ∃ P : ProbabilityMeasure Copies,
      MeasurePreserving Prod.fst (P : Measure Copies) ν ∧
      MeasurePreserving Prod.snd (P : Measure Copies) (Measure.pi fun _ => (ν : Measure Passage)) ∧
      Except (σ.prod P : Measure Coupling) ε (fun w =>
        ∀ g : Line, LipschitzWith 2 g → ∀ i, ∀ y ∈ Icc (a i) (b i),
          Profiles.evolve τ (w.1+g,w.2.1) y =
            sSup (offer τ (w.1+g,w.2.2 i) y '' enlarged τ R (a i) (b i)))) :
    Paired σ ν τ d a b c e (ε + 2*δ^2) := by
  obtain ⟨P,hP,hQ,he⟩ := hp _ _ (by intro i;fin_cases i;exact hab;exact hce)
    (by intro i;fin_cases i;exact hb;exact hc) (separated he hd)
  refine ⟨P,original_law hP σ,resampled_law hQ σ,coupling h hQ (he.imp ?_)⟩
  intro w hw i y hy
  simpa only [add_zero,enlarged,hd,original,output_value] using hw 0 zero_lip i y hy

end
end KPZ.Jump
