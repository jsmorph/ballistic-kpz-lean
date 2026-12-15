module

public import KPZ.Jump.Association.Closed
public import KPZ.Jump.Association.Probability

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

variable {P Q₀ : FieldLaw} {τ' : Time}

def Competitive (M δ x : ℝ) (τ : Time) (y : ℝ) (w : Pair) :=
  ∀ v ∈ Icc (-M) M, offer τ w y v ≤ offer τ w y x + δ

def chance (σ : LineLaw) (P : FieldLaw) (M δ x : ℝ) (τ : Time) (y : ℝ) :=
  (σ.prod P : Measure Pair).real {w | Competitive M δ x τ y w}

abbrev Inputs := Line × Passage × Passage

def Twin (M δ x : ℝ) (τ τ' : Time) (y z : ℝ) (v : Inputs) :=
  Competitive M δ x τ y (v.1,v.2.2) ∧ Competitive M δ x τ' z (-v.1,v.2.1)

theorem closed_competitive {Ω : Type*} [TopologicalSpace Ω]
    {Y : Ω → ℝ} {w : Ω → Pair} (hY : Continuous Y) (hw : Continuous w)
    (M δ x : ℝ) (τ : Time) :
    IsClosed {p | Competitive M δ x τ (Y p) (w p)} := by
  simp only [Competitive,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le
    (continuous_offer continuous_const hw hY continuous_const)
    ((continuous_offer continuous_const hw hY continuous_const).add continuous_const)

theorem closed_twin {Ω : Type*} [TopologicalSpace Ω] {Y Z : Ω → ℝ} {w : Ω → Inputs}
    (hY : Continuous Y) (hZ : Continuous Z) (hw : Continuous w)
    (M δ x : ℝ) (τ τ' : Time) :
    IsClosed {p | Twin M δ x τ τ' (Y p) (Z p) (w p)} :=
  (closed_competitive hY (hw.fst.prodMk hw.snd.snd) M δ x τ).inter
    (closed_competitive hZ (hw.fst.neg.prodMk hw.snd.fst) M δ x τ')

theorem chance_test (σ : LineLaw) (P : FieldLaw) (M δ x : ℝ) (τ : Time) :
    Test 1 (chance σ P M δ x τ) :=
  partial_test (σ.prod P : Measure Pair)
    (closed_competitive continuous_snd continuous_fst M δ x τ).measurableSet

theorem competitive_rebase (M δ x y r : ℝ) (τ : Time) (f : Line) (F : Passage) :
    Competitive M δ x τ y (rebase f r,F) ↔ Competitive M δ x τ y (f,F) := by
  unfold Competitive
  apply forall_congr'
  intro v
  apply forall_congr'
  intro _
  simp only [offer,rebase_apply]
  constructor <;> intro h <;> linarith

theorem twin_rebase (M δ x y z r : ℝ) (τ τ' : Time) (f : Line) (F G : Passage) :
    Twin M δ x τ τ' y z (rebase f r,F,G) ↔ Twin M δ x τ τ' y z (f,F,G) := by
  simp only [Twin,competitive_rebase,← neg_rebase]

theorem twin_fixed (h : Brownian.Law σ V) (M δ x y z : ℝ) (τ τ' : Time) (F G : Passage) :
    (σ : Measure Line).real {f | Twin M δ x τ τ' y z (f,G,F)} ≤
    (σ : Measure Line).real {f | Competitive M δ x τ y (f,F)} *
    (σ : Measure Line).real {f | Competitive M δ x τ' z (f,G)} := by
  let A (v : ℝ) := {f : Line | offer τ (f,F) y v ≤ offer τ (f,F) y x + δ}
  let B (v : ℝ) := {f : Line | offer τ' (-f,G) z v ≤ offer τ' (-f,G) z x + δ}
  have hA (v) : IsClosed (A v) := isClosed_le
    (continuous_offer continuous_const (continuous_id.prodMk continuous_const)
      continuous_const continuous_const)
    ((continuous_offer continuous_const (continuous_id.prodMk continuous_const)
      continuous_const continuous_const).add continuous_const)
  have hB (v) : IsClosed (B v) := isClosed_le
    (continuous_offer continuous_const (continuous_id.neg.prodMk continuous_const)
      continuous_const continuous_const)
    ((continuous_offer continuous_const (continuous_id.neg.prodMk continuous_const)
      continuous_const continuous_const).add continuous_const)
  have ho : Association.Opposed x A B := by
    intro v f g hfg
    simp only [A,B,mem_ofPred,offer,ContinuousMap.neg_apply]
    constructor <;> intro h <;> linarith
  have he := Association.closed_sets h hA hB ho (Icc (-M) M) (Icc (-M) M)
  have hm : MeasurableSet {f : Line | Competitive M δ x τ' z (f,G)} :=
    (closed_competitive continuous_const (continuous_id.prodMk continuous_const)
      M δ x τ').measurableSet
  have h₁ : (⋂ v ∈ Icc (-M) M, A v) = {f : Line | Competitive M δ x τ y (f,F)} := by
    ext; simp [A,Competitive]
  have h₂ : (⋂ v ∈ Icc (-M) M, B v) =
      (fun f : Line => -f) ⁻¹' {f | Competitive M δ x τ' z (f,G)} := by
    ext; simp [B,Competitive]
  rw [h₁,h₂,(Flat.neg_law h).measureReal_preimage hm.nullMeasurableSet] at he
  exact he

theorem twin_bound (h : Brownian.Law σ V) (P Q : FieldLaw) (M δ x y z : ℝ) (τ τ' : Time) :
    (σ.prod (Q.prod P) : Measure Inputs).real {w | Twin M δ x τ τ' y z w} ≤
      chance σ P M δ x τ y * chance σ Q M δ x τ' z := by
  have ht : MeasurableSet {w : Inputs | Twin M δ x τ τ' y z w} :=
    (closed_twin continuous_const continuous_const continuous_id M δ x τ τ').measurableSet
  have hf : MeasurableSet {w : Pair | Competitive M δ x τ y w} :=
    (closed_competitive continuous_const continuous_id M δ x τ).measurableSet
  have hg : MeasurableSet {w : Pair | Competitive M δ x τ' z w} :=
    (closed_competitive continuous_const continuous_id M δ x τ').measurableSet
  have hi := partial_test (σ : Measure Line) ht
  have hj := ((partial_test (σ : Measure Line) hg).comp
    (show Measurable (fun w : Passage × Passage => w.1) from measurable_fst)).mul
    ((partial_test (σ : Measure Line) hf).comp measurable_snd)
  rw [chance,chance,ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_prod,
    ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_prod,probability_left ht,
    probability_left hf,probability_left hg,mul_comm,← integral_prod_mul]
  apply integral_mono (hi.integrable _) (hj.integrable _)
  intro v
  exact (twin_fixed h M δ x y z τ τ' v.2 v.1).trans_eq (mul_comm _ _)

def avgChance (σ : LineLaw) (Q : FieldLaw) (ρ : ProbabilityMeasure ℝ)
    (M δ x : ℝ) (τ : Time) (z : ℝ) :=
  ∫ W, chance σ Q M δ x τ (z+W) ∂(ρ : Measure ℝ)

theorem avgChance_nonneg (σ : LineLaw) (Q : FieldLaw) (ρ : ProbabilityMeasure ℝ)
    (M δ x : ℝ) (τ : Time) (z : ℝ) :
    0 ≤ avgChance σ Q ρ M δ x τ z := integral_nonneg fun _ => measureReal_nonneg

theorem twin_averaged (h : Brownian.Law σ V) (P Q : FieldLaw) (ρ : ProbabilityMeasure ℝ)
    (M δ x y z : ℝ) (τ τ' : Time) :
    (ρ.prod (σ.prod (Q.prod P)) : Measure (ℝ × Inputs)).real
      {w | Twin M δ x τ τ' y (z+w.1) w.2} ≤
      chance σ P M δ x τ y * avgChance σ Q ρ M δ x τ' z := by
  have hm : MeasurableSet {w : ℝ × Inputs | Twin M δ x τ τ' y (z+w.1) w.2} :=
    (closed_twin continuous_const (continuous_const.add continuous_fst)
      continuous_snd M δ x τ τ').measurableSet
  rw [ProbabilityMeasure.toMeasure_prod,probability_right hm,avgChance,← integral_const_mul]
  have hi := partial_test (σ.prod (Q.prod P) : Measure Inputs) (hm.preimage measurable_swap)
  have hj := ((chance_test σ Q M δ x τ').comp (show Measurable (fun W : ℝ => z+W)
    by fun_prop)).integrable (ρ : Measure ℝ)
  exact integral_mono (hi.integrable _) (hj.const_mul _) (fun W =>
    twin_bound h P Q M δ x y (z+W) τ τ')

end
end KPZ.Jump
