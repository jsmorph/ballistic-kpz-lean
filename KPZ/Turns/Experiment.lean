module

public import KPZ.Turns.Routes
public import KPZ.IndependentProducts

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

abbrev Pair := History × History
abbrev Panels := Slice × Slice
abbrev Gaps := (Slice × Slice) × Slice
abbrev Sample := Panels × Gaps

abbrev panels (n : ℕ) := (clocks n).prod (clocks n)
abbrev gaps (h : ℕ) := ((clocks h).prod (clocks h)).prod (clocks h)
abbrev experiment (n h : ℕ) := (panels n).prod (gaps h)

def total (n h : ℕ) := 2*n+3*h

def assemble (ω : Sample) :=
  join (join (join (ω.2.1.1,ω.1.1), join (ω.2.1.2,ω.1.2)),ω.2.2)

theorem assemble_law (n h : ℕ) :
    MeasurePreserving assemble (experiment n h) (clocks (total n h)) := by
  let μ := clocks h
  let ν := clocks n
  have h₁ := (measurePreserving_prodAssoc (panels n) (μ.prod μ) μ).symm
    MeasurableEquiv.prodAssoc
  have hs : MeasurePreserving Prod.swap ((panels n).prod (μ.prod μ)) ((μ.prod μ).prod (panels n)) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have h₂ := (exchange_products μ μ ν ν).comp hs
  have h₃ := ((join_clocks h n).prod (join_clocks h n)).comp h₂
  have h₄ := (join_clocks _ _).comp h₃
  have h₅ := (join_clocks _ _).comp ((h₄.prod (MeasurePreserving.id μ)).comp h₁)
  rw [show (total n h:ℝ≥0) = h+n+(h+n)+h by unfold total;push_cast;ring]
  exact h₅

def Clean (ω : Sample) := Consistent ω.1.1 ∧ Consistent ω.1.2 ∧
  Consistent ω.2.1.1 ∧ Consistent ω.2.1.2 ∧ Consistent ω.2.2 ∧ FiniteDepth (assemble ω) 0

theorem clean (n h : ℕ) : ∀ᵐ ω ∂experiment n h, Clean ω := by
  have hp : ∀ᵐ ω ∂panels n, Consistent ω.1 ∧ Consistent ω.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (clocks_consistent n)).and
      (Measure.quasiMeasurePreserving_snd.ae (clocks_consistent n))
  have hg : ∀ᵐ ω ∂panels h, Consistent ω.1 ∧ Consistent ω.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (clocks_consistent h)).and
      (Measure.quasiMeasurePreserving_snd.ae (clocks_consistent h))
  have he : ∀ᵐ ω ∂gaps h, (Consistent ω.1.1 ∧ Consistent ω.1.2) ∧ Consistent ω.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hg).and
      (Measure.quasiMeasurePreserving_snd.ae (clocks_consistent h))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
    Measure.quasiMeasurePreserving_snd.ae he,
    (assemble_law n h).quasiMeasurePreserving.ae (finite_depth _)] with ω h₁ h₂ h₃
  exact ⟨h₁.1,h₁.2,h₂.1.1,h₂.1.2,h₂.2,h₃ 0⟩

namespace Strip

variable (R : Strip)

theorem runs_law (n : ℕ) (s : Bool) :
    MeasurePreserving (R.runs s) (panels n) (R.pairLaw n) := by
  have he (b : Bool) : MeasurePreserving (R.observe b s) (clocks n) (historyLaw R.box n) :=
    (clocks_in n _).comp (relabel_clocks (R.route b s) n)
  exact (he false).prod (he true)

theorem joint_law (n : ℕ) :
    MeasurePreserving (fun ω : Panels => (R.runs false ω,R.runs true ω)) (panels n)
      ((R.pairLaw n).prod (R.pairLaw n)) :=
  (exchange_products _ _ _ _).comp ((R.observe_pair n false).prod (R.observe_pair n true))

def result (n : ℕ) (a M : ℝ) (q : Pair) := R.yieldAt n a M q.1 + R.yieldAt n a M q.2

def squares (n : ℕ) (a M : ℝ) (q : Pair) :=
  (max (R.yieldAt n a M q.1) 0)^2 + (max (R.yieldAt n a M q.2) 0)^2

def alternative (n : ℕ) (a M : ℝ) (s : Bool) (ω : Sample) :=
  R.result n a M (R.runs s ω.1)

def alternativeSquares (n : ℕ) (a M : ℝ) (s : Bool) (ω : Sample) :=
  R.squares n a M (R.runs s ω.1)

theorem choose_law (n h : ℕ) (s : Bool) :
    MeasurePreserving (fun ω : Sample => R.runs s ω.1) (experiment n h) (R.pairLaw n) :=
  (R.runs_law n s).comp measurePreserving_fst

theorem alternatives_law (n h : ℕ) :
    MeasurePreserving (fun ω : Sample => (R.runs false ω.1,R.runs true ω.1)) (experiment n h)
      ((R.pairLaw n).prod (R.pairLaw n)) :=
  (R.joint_law n).comp measurePreserving_fst

end Strip

end
end KPZ.Turns
