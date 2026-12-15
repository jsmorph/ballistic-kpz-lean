module

public import KPZ.Jump.Average.Joint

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

variable {P Q₀ : FieldLaw} {ρ : ProbabilityMeasure ℝ} {μ μ' : Measure Duo}
    {S T₀ : Set ℝ} {θ : Params}

def weight (θ : Params) (σ : LineLaw) (P : FieldLaw) (u M x : ℝ) :=
  ∑ j, chance σ P M (10*fluct u) x θ.t (θ.x j)

structure Estimates (θ : Params) (σ : LineLaw) (P Q : FieldLaw)
    (ρ : ProbabilityMeasure ℝ) (u K M : ℝ) : Prop where
  large : 20 ≤ u
  brownian : Brownian.Law σ 2
  forward : Controls σ P θ.t u K M
  backward : Controls σ Q θ.s u K M
  terminal : ∀ j, |θ.x j| ≤ K
  inside : ∀ᵐ W ∂(ρ : Measure ℝ), ∀ i, |θ.z i+W| ≤ K
  average : ∀ x i, avgChance σ Q ρ M (10*fluct u) x θ.s (θ.z i) ≤ 1/u^68
  total : (∑ i ∈ Finset.range (count M (gapSize u)),
    weight θ σ P u M (center M (gapSize u) i)) ≤ θ.n*u^4

theorem estimates (hp : Normalized σ P) (hq : Normalized σ Q₀)
    (hρ : Averaging ρ) {n m : ℕ} (α x : Fin n → ℝ) (β z : Fin m → ℝ)
    (hl : (∑ j, α j) + ∑ i, β i = 0)
    (ha : 0 < a) (b : ℝ) :
    ∀ᶠ u : ℝ in atTop, ∃ K M : ℝ, ∀ s t : Time, s.val ∈ Icc a b → t.val ∈ Icc a b →
      Estimates ⟨n,m,s,t,α,x,β,z,hl⟩ σ P Q₀ ρ u K M := by
  obtain ⟨C,hC,hb,hc⟩ := hρ
  let K := 1+C+(∑ i, |z i|)+∑ j, |x j|
  have h₁ : 0 ≤ ∑ i, |z i| := by positivity
  have h₂ : 0 ≤ ∑ j, |x j| := by positivity
  have hK : 1 ≤ K := by unfold K; linarith
  have hz (i) : |z i| + C ≤ K := by
    have hi : |z i| ≤ ∑ j, |z j| :=
      Finset.single_le_sum (f := fun j => |z j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    unfold K; linarith only [hi,h₂]
  have hx (j) : |x j| ≤ K := by
    have hi : |x j| ≤ ∑ i, |x i| :=
      Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    unfold K; linarith only [hi,hC,h₁]
  filter_upwards [controls hp hq ha b hK,eventually_ge_atTop (20:ℝ),
    Force.averaged_chance hq hC hc hb,Force.chance_sum hp.brownian P] with u hu hu' hv hw
  obtain ⟨M,hM⟩ := hu
  refine ⟨K,M,fun s t hs ht => ?_⟩
  have hi := (hM s hs).2
  have hj := (hM t ht).1
  refine ⟨hu',hp.brownian,hj,hi,hx,?_,?_,?_⟩
  case refine_3 =>
    unfold weight
    rw [Finset.sum_comm]
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => hw _ hj.size hj.small t (x j)))
  · filter_upwards [hb] with W hW i
    exact (abs_add_le _ _).trans ((add_le_add le_rfl hW).trans (hz i))
  intro x i
  have he : error u ≤ 1/u^70 :=
    one_div_le_one_div_of_le (pow_pos (by linarith) _)
      (pow_le_pow_right₀ (by linarith) (by decide : 70 ≤ 240))
  exact hv s (M/2) M (z i) x (hi.winner.mono he) (by linarith only [hi.margin,hz i])

theorem Estimates.positive (h : Estimates θ σ P Q₀ ρ u K M) : 0 < u :=
  lt_of_lt_of_le (by norm_num) h.large

theorem Estimates.stable (h : Estimates θ σ P Q₀ ρ u K M) [IsProbabilityMeasure μ]
    (hr : Except μ (10*error u) (Regular M (gapSize u) (fluct u))) :
    Except (law ρ μ P Q₀) (12*error u) (Stable θ M (gapSize u) (fluct u)) := by
  have h₀ : MeasurePreserving Prod.fst (law ρ μ P Q₀) ρ := measurePreserving_fst
  have h₁ : MeasurePreserving (fun w : Sample => w.2.1) (law ρ μ P Q₀) μ :=
    measurePreserving_fst.comp measurePreserving_snd
  have h₂ : MeasurePreserving (fun w : Sample => w.2.2) (law ρ μ P Q₀) (Q₀.prod P) :=
    measurePreserving_snd.comp measurePreserving_snd
  have h₃ := h.forward.osc.pull (measurePreserving_snd.comp h₂)
  have h₄ := h.backward.osc.pull (measurePreserving_fst.comp h₂)
  rw [show 12*error u = 10*error u+(error u+error u) by ring]
  apply ((hr.pull h₁).and (h₃.and h₄)).eventually
  filter_upwards [h₀.quasiMeasurePreserving.ae h.inside] with w hw hg
  exact ⟨hg.1,hg.2.1,hg.2.2,fun j => (h.terminal j).trans h.forward.inside,
    fun i => (hw i).trans h.forward.inside⟩

end Average

end
end KPZ.Jump
