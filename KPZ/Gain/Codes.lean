module

public import KPZ.Gain.Frames
public import KPZ.Range.Letters
public import KPZ.Range.Partition

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open Response Response.Coordinates
open scoped ENNReal NNReal
noncomputable section

variable {n N M : ℕ} {K : Type} {s : ℝ≥0}

open Range Fields Calibration Barrier
open CurvatureVariance.Infra.Entropy

variable {L T : ℕ} {P : Partition s K} {u δ α : ℝ}

structure Coding (P : Partition s K) (N : ℕ) (u δ α : ℝ) where
  code : K → History → Fin N
  good : K → Set Slice
  meas : ∀ k, Measurable (code k)
  measurable : ∀ k, MeasurableSet (good k)
  rare : ∀ k, (clocks s).real (good k)ᶜ ≤ δ
  atom : ∀ k j, (clocks s) {ω | code k (ω (P.box k)) = j} = 0 ∨
    ENNReal.ofReal α ≤ (clocks s) {ω | code k (ω (P.box k)) = j}
  compare : ∀ k ω, ω ∈ good k → ∀ ν, ν ∈ good k →
    code k (ω (P.box k)) = code k (ν (P.box k)) → ∀ x ∈ P.box k, ∀ y ∈ P.box k,
      Attained s (P.box k) x y ω → passageScore x y ν ≠ ⊥ ∧
      Q0 s x y ν-Q0 s x y ω ≤ u*beta s
  draw : K → Decoder N
  original : ∀ k x, (draw k).label x = code k (read x 0 s (P.box k))

theorem codes (hL : 1 ≤ L) (hu : 0 < u) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ᶠ s : ℝ≥0 in atTop,
      ∀ {K : Type} [Fintype K] {P : Partition s K} {M T : ℕ}, P.Fits L M T →
        Nonempty (Coding P N u δ α) := by
  obtain ⟨N,hN,α,hα,hα',h⟩ := Range.letters (L := L) (by exact_mod_cast hL) hu hδ
  refine ⟨N,hN,α,hα,hα',?_⟩
  filter_upwards [h] with s hs K _ P M T hP
  choose c G hc hG hr hm hd using fun k => hs (P.center k) (P.box k) (hP.near k)
  have hx (k : K) : Measurable (fun x => c k (read x 0 s (P.box k))) :=
    (hc k).comp ((measurable_pi_apply (P.box k)).comp (read_initial s).measurable)
  choose d he using fun k => decoder (hx k)
  exact ⟨⟨c,G,hc,hG,hr,hm,hd,d,fun k x => congrFun (he k) x⟩⟩

namespace Coding

variable (c : Coding P N u δ α)

def factory (n : ℕ) (b : Fin n × K) := c.draw b.2

abbrev μ (n : ℕ) := Decoder.measures (c.factory n)

abbrev sample (x : Decoder.Draw n N K) := Decoder.render s (c.factory n) P.tag x

abbrev frame (m : ℕ) (x : Decoder.Draw n N K) :=
  Decoder.frame s (c.factory n) P.tag m x

abbrev costFn (m : Fin M) (x : Decoder.Draw n N K) :=
  Decoder.score s (c.factory n) P.tag m x

theorem mass (b : Fin n × K) (j : Decoder.Data N (.inl b)) :
    c.μ n (.inl b) {j} = 0 ∨ ENNReal.ofReal α ≤ c.μ n (.inl b) {j} := by
  change Fin N at j
  change law.map (c.draw b.2).label {j} = _ ∨ _ ≤ law.map (c.draw b.2).label {j}
  let A := {ω : Slice | c.code b.2 (ω (P.box b.2)) = j}
  have hm : MeasurableSet A := ((c.meas _).comp (measurable_pi_apply _)) (measurableSet_singleton j)
  have he : law.map (c.draw b.2).label {j} = clocks s A := by
    rw [Measure.map_apply (c.draw b.2).measurable (measurableSet_singleton j),
      ← (read_initial s).measure_preimage hm.nullMeasurableSet]
    congr 1
    ext x
    exact (congrArg (· = j) (c.original b.2 x)).to_iff
  rw [he]
  exact c.atom b.2 j

end Coding

end
end KPZ.Gain
