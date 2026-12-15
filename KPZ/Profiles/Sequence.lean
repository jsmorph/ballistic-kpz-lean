module

public import KPZ.Profiles.Tightness
public import KPZ.Profiles.Ratios
public import KPZ.Geodesics.Laws.Theorem

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

open scoped Intrinsic
variable {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time}

abbrev Pair := Line × Intrinsic.Passage
abbrev PairLaw := ProbabilityMeasure Pair

def env (n : ℕ) := Intrinsic.law n (spatialWidth n) (beta n)

structure Converges (ρ : ProbabilityMeasure Profile) (κ : ℕ → ℕ)
    (A₀ W₀ : Curve) (σ : LineLaw) (ν : FieldLaw) : Prop where
  large : Tendsto κ atTop atTop
  height : Tendsto (fun j => amplitude.curve (κ j)) atTop (𝓝 A₀)
  space : Tendsto (fun j => width.curve (κ j)) atTop (𝓝 W₀)
  profile : Tendsto (fun j => lineLaw ρ (κ j)) atTop (𝓝 σ)
  kernel : Tendsto (fun j => env (κ j)) atTop (𝓝 ν)

theorem subsequence (hρ : StationarySlopes ρ) (hk : Tendsto κ atTop atTop) :
    ∃ (A₀ W₀ : Curve) (σ : LineLaw) (ν : FieldLaw) (φ : ℕ → ℕ),
      StrictMono φ ∧ Converges ρ (κ ∘ φ) A₀ W₀ σ ν := by
  obtain ⟨A,φ,hφ,hA⟩ := amplitude.bounds.subseq κ
  obtain ⟨W,ψ,hψ,hW⟩ := width.bounds.subseq (κ ∘ φ)
  have ht := (tight hρ).subset (range_comp_subset_range (κ ∘ φ ∘ ψ) _)
  obtain ⟨σ,α,hα,hσ⟩ := exists_subseq_tendsto_of_tight
    (fun i => lineLaw ρ (κ (φ (ψ i)))) ht
  have hm := hφ.comp (hψ.comp hα)
  obtain ⟨ν,β,hβ,hν,_⟩ := Geodesics.Laws.pressure_fields.subsequence (hk.comp hm.tendsto_atTop)
  have hmb := hm.comp hβ
  exact ⟨A,W,σ,ν,_,hmb,hk.comp hmb.tendsto_atTop,
    hA.comp (hψ.comp (hα.comp hβ)).tendsto_atTop,
    hW.comp (hα.comp hβ).tendsto_atTop,hσ.comp hβ.tendsto_atTop,hν⟩

variable (hl : Converges ρ κ A₀ W₀ σ ν)
include hl

theorem Converges.pair :
    Tendsto (fun j => (lineLaw ρ (κ j)).prod (env (κ j))) atTop (𝓝 (σ.prod ν)) :=
  ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hl.profile.prodMk_nhds hl.kernel)

theorem Converges.field : Geodesics.Laws.Limit ν :=
  (Geodesics.Laws.pressure_fields.limits hl.large hl.kernel).1

theorem Converges.coercivity :
    ∃ η : ℝ, 0 < η ∧ ∀ᵐ F ∂(ν : Measure Intrinsic.Passage), Geodesics.Free.Coercive η F :=
  (Geodesics.Laws.pressure_fields.limits hl.large hl.kernel).2.growth

theorem Converges.height_pos (τ : Time) : 0 < A₀ τ :=
  (amplitude.limits hl.large hl.height).2.1 τ

theorem Converges.width_pos (τ : Time) : 0 < W₀ τ :=
  (width.limits hl.large hl.space).2.1 τ

theorem Converges.height_ratio (τ : Time) :
    Tendsto (fun j => beta (stretch (κ j) τ) / beta (κ j)) atTop (𝓝 (A₀ τ)) :=
  ((continuous_eval_const τ).tendsto _).comp hl.height

theorem Converges.width_ratio (τ : Time) :
    Tendsto (fun j => spatialWidth (stretch (κ j) τ) / spatialWidth (κ j)) atTop (𝓝 (W₀ τ)) :=
  ((continuous_eval_const τ).tendsto _).comp hl.space

theorem Converges.width_large :
    Tendsto (fun j => spatialWidth (κ j)) atTop atTop :=
  (spatialWidth_tendsto beta_growth).comp (tendsto_natCast_atTop_atTop.comp hl.large)

theorem Converges.positive : ∀ᶠ j in atTop, 0 < κ j := hl.large.eventually (eventually_gt_atTop 0)

theorem Converges.stretch_large (τ : Time) :
    Tendsto (fun j => stretch (κ j) τ) atTop atTop := (Profiles.stretch_large τ).comp hl.large

theorem Converges.stretch_width_large (τ : Time) :
    Tendsto (fun j => spatialWidth (stretch (κ j) τ)) atTop atTop :=
  (spatialWidth_tendsto beta_growth).comp (hl.stretch_large τ)

end
end KPZ.Profiles
