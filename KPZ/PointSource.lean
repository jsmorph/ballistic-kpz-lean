module

public import KPZ.Flat.Rows
public import KPZ.Profiles.Canonical

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Profiles Equilibrium Drift Intrinsic Geodesics KPZDirectedLandscape

namespace PointSource

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ} {A₀ W₀ : Curve}
  {σ : LineLaw} {P Q : FieldLaw}

def deposition (n : ℕ) :=
  Spatial.layerLaw n ((12:ℝ)^(1/6:ℝ)*spatialWidth n) (cubeScale 12 * beta n)

theorem comparison (hQ : Laws.Limit Q) (ha : Reference.Approximation Q)
    (hp : Normalized σ P) (ho : Spatial.OutputBound σ P) (hs : Flat.Growth σ)
    (τ : Time) (s x : ℝ) :
    P.map (Flat.fromPoint τ s x) = Q.map (Flat.row τ) := by
  have hq := Reference.quadratic_shape hQ ha
  have hc := Reference.coercivity hQ hq
  have hn := Reference.normalized hp.brownian hs hQ hc hq ha
  have he := ha.adjoint hp.brownian hs hQ hc
  have hu : Jump.Averaged σ P Q :=
    Jump.averaged hp hn ho ((ReferenceSpatial.kernel ha).output hn.bounds) he
  have hi := (Flat.agreement hp hn hs he hu τ).from_point hp hn hs s x
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
  exact hi.map_eq

theorem deposit_limit (hQ : Laws.Limit Q) (ha : Reference.Approximation Q)
    (τ : Time) (s x : ℝ) :
    Tendsto (fun n => (deposition n).map (Flat.fromPoint τ s x))
      atTop (𝓝 (Q.map (Flat.row τ))) := by
  obtain ⟨ρ,hρ⟩ := stationary_slopes
  apply tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨_,_,σ,P,φ,_,hl⟩ := Profiles.subsequence hρ hk
  have hb := hl.canonical hρ
  have hp := zoom_normalized hρ hl hb standard_pos
  have hs := Flat.zoom_sublinear standard_pos (Profiles.sublinear hρ hl)
  have he := comparison hQ ha hp (Spatial.output hρ hl hb standard_pos) hs τ s x
  have ht := Spatial.layer_limit hl standard_pos
  rw [ell_standard_sq,ell_standard] at ht
  rw [← he]
  exact ⟨φ,ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht
    (Flat.continuous_fromPoint τ s x)⟩

private theorem standard_input : ∃ σ : LineLaw, Brownian.Law σ 2 ∧ Flat.Growth σ := by
  obtain ⟨ρ,hρ⟩ := stationary_slopes
  obtain ⟨_,_,σ,_,_,_,hl⟩ := Profiles.subsequence hρ tendsto_id
  have hb := zoom_brownian (hl.canonical hρ) standard_pos
  have hs := Flat.zoom_sublinear standard_pos (Profiles.sublinear hρ hl)
  exact ⟨_,hb,hs⟩

theorem exponential_limit (hQ : Laws.Limit Q) (ha : Reference.Approximation Q)
    (τ : Time) (s x : ℝ) :
    Tendsto (fun n => (ReferenceCompact.law n).map (Flat.fromPoint τ s x))
      atTop (𝓝 (Q.map (Flat.row τ))) := by
  obtain ⟨σ,hb,hs⟩ := standard_input
  apply tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨f,hf,hkf⟩ := strictMono_subseq_of_tendsto_atTop hk
  have ht := ReferenceCompact.tight.subset (Set.range_comp_subset_range (k ∘ f) _)
  obtain ⟨P,g,hg,hP⟩ := FieldProbability.exists_subseq_tendsto_of_tight (fun i => ReferenceCompact.law (k (f i))) ht
  have hfg := hkf.comp hg
  have hv : ReferenceCompact.Converges ((k ∘ f) ∘ g) P := ⟨hfg.tendsto_atTop,hP⟩
  obtain ⟨h₁,h₂,h₃⟩ := ReferenceCompact.limit hv hfg
  have hp := Reference.normalized hb hs h₁ (Reference.coercivity h₁ h₂) h₂ h₃
  have he := comparison hQ ha hp ((ReferenceSpatial.kernel h₃).output hp.bounds) hs τ s x
  rw [← he]
  exact ⟨f ∘ g,ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP
    (Flat.continuous_fromPoint τ s x)⟩

end PointSource

open PointSource

theorem point_source :
    ∃ Q : FieldLaw, Laws.Limit Q ∧ Reference.Approximation Q ∧
      Slabs.Realizes Q GOE.tracyWidom (cubeScale 4)⁻¹ ∧
      ∀ (τ : Time) (s x : ℝ),
        Tendsto (fun n => (deposition n).map (Flat.fromPoint τ s x))
          atTop (𝓝 (Q.map (Flat.row τ))) ∧
        Tendsto (fun n => (ReferenceCompact.law n).map (Flat.fromPoint τ s x))
          atTop (𝓝 (Q.map (Flat.row τ))) := by
  obtain ⟨Q,hQ,hq,ha⟩ := ReferenceCompact.reference
  obtain ⟨σ,hb,hs⟩ := standard_input
  have hn := Reference.normalized hb hs hQ (Reference.coercivity hQ hq) hq ha
  exact ⟨Q,hQ,ha,ha.realizes hs hn Triangle.flat_exponential,fun τ s x =>
    ⟨deposit_limit hQ ha τ s x,exponential_limit hQ ha τ s x⟩⟩

end
end KPZ
