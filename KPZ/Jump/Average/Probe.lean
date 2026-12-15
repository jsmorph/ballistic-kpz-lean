module

public import KPZ.Jump.Fixed.Controls
public import KPZ.Flat.Cancel
public import KPZ.Jump.Vector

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

namespace Average

open Fixed

structure Params where
  n : ℕ
  m : ℕ
  s : Time
  t : Time
  α : Fin n → ℝ
  x : Fin n → ℝ
  β : Fin m → ℝ
  z : Fin m → ℝ
  balanced : (∑ j, α j) + ∑ i, β i = 0

abbrev Sample := ℝ × Duo × Passage × Passage

def law (ρ : ProbabilityMeasure ℝ) (μ : Measure Duo) (P Q : FieldLaw) : Measure Sample :=
  (ρ : Measure ℝ).prod (μ.prod (Q.prod P : Measure (Passage × Passage)))

instance (ρ : ProbabilityMeasure ℝ) (μ : Measure Duo) [IsProbabilityMeasure μ]
    (P Q : FieldLaw) : IsProbabilityMeasure (law ρ μ P Q) := by unfold law;infer_instance

def value (r : Time) (S : Set ℝ) (w : Pair) (y : ℝ) := sSup (offer r w y '' S)

def past (θ : Params) (S : Set ℝ) (w : Sample) (i : Fin θ.m) :=
  -value θ.s S (-w.2.1.1,w.2.2.1) (θ.z i+w.1)

def future (θ : Params) (S : Set ℝ) (w : Sample) (j : Fin θ.n) :=
  value θ.t S (w.2.1.2,w.2.2.2) (θ.x j)

def probe (θ : Params) (S T : Set ℝ) (w : Sample) :=
  vectorCharacter θ.α θ.β (future θ T w) (past θ S w)

def mean (θ : Params) (ρ : ProbabilityMeasure ℝ) (μ : Measure Duo) (P Q : FieldLaw)
    (S T : Set ℝ) := ∫ w, probe θ S T w ∂law ρ μ P Q

variable {P Q₀ : FieldLaw} {ρ : ProbabilityMeasure ℝ} {μ μ' : Measure Duo}
    {S T₀ : Set ℝ} {θ : Params}

@[fun_prop] theorem continuous_value {X : Type*} [TopologicalSpace X]
    {w : X → Pair} {y : X → ℝ} (r : Time) (hs : IsCompact S)
    (hw : Continuous w) (hy : Continuous y) :
    Continuous (fun z => value r S (w z) (y z)) :=
  hs.continuous_sSup (f := fun z x => offer r (w z) (y z) x)
    (continuous_offer continuous_const (hw.comp continuous_fst) (hy.comp continuous_fst)
      continuous_snd)

theorem continuous_probe (θ : Params) (hs : IsCompact S) (ht : IsCompact T₀) :
    Continuous (probe θ S T₀) := by
  refine (continuous_vectorCharacter θ.α θ.β).comp (f := fun w : Sample =>
    (future θ T₀ w,past θ S w)) ?_
  exact Continuous.prodMk
    (continuous_pi fun j => continuous_value θ.t ht (continuous_snd.fst.snd.prodMk continuous_snd.snd.snd)
      continuous_const)
    (continuous_pi fun i => (continuous_value θ.s hs
      (continuous_snd.fst.fst.neg.prodMk continuous_snd.snd.fst)
      (continuous_const.add continuous_fst)).neg)

@[simp] theorem norm_probe (θ : Params) (S T : Set ℝ) (w : Sample) :
    ‖probe θ S T w‖ = 1 := norm_vectorCharacter _ _ _ _

theorem integrable_probe (θ : Params) (hs : IsCompact S) (ht : IsCompact T₀)
    (μ₀ : Measure Sample) [IsFiniteMeasure μ₀] : Integrable (probe θ S T₀) μ₀ :=
  .of_bound (continuous_probe θ hs ht).aestronglyMeasurable 1
    (ae_of_all _ fun _ => (norm_probe _ _ _ _).le)

theorem value_eq {f g : Line} (he : EqOn f g S) (τ : Time) (F : Passage) (y : ℝ) :
    value τ S (f,F) y = value τ S (g,F) y := by
  unfold value
  exact congrArg sSup (image_congr (fun x hx => congrArg (· + _) (he hx)))

theorem probe_eq {v w : Duo} (hi : EqOn v.1 w.1 S) (ho : EqOn v.2 w.2 T₀)
    (θ : Params) (W : ℝ) (Z : Passage × Passage) :
    probe θ S T₀ (W,v,Z) = probe θ S T₀ (W,w,Z) := by
  refine congrArg₂ (vectorCharacter θ.α θ.β) (funext fun j => value_eq ho _ _ _) ?_
  exact funext fun i => congrArg Neg.neg (value_eq (f := -v.1) (g := -w.1)
    (fun x hx => congrArg Neg.neg (hi hx)) _ _ _)

end Average

end
end KPZ.Jump
