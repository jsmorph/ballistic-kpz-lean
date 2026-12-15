module

public import KPZ.Transition.Endpoints
public import KPZ.Transition.Wedges
public import KPZ.Transition.Flat
public import KPZ.PointSource
public import KPZ.Corner.Landscape

public section

namespace KPZ.Transition

open MeasureTheory ProbabilityTheory Filter Topology
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift PointSource

variable {σ : LineLaw} {P Q : FieldLaw} {k : ℕ → ℕ}

theorem agreement_reference (hQ : Laws.Limit Q) (ha : Reference.Approximation Q)
    (hp : Normalized σ P) (ho : Spatial.OutputBound σ P) (hs : Flat.Growth σ) :
    Normalized σ Q ∧ ∀ τ, Agreement σ P Q τ := by
  have hq := Reference.quadratic_shape hQ ha
  have hc := Reference.coercivity hQ hq
  have hn := Reference.normalized hp.brownian hs hQ hc hq ha
  have he := ha.adjoint hp.brownian hs hQ hc
  exact ⟨hn,agreement hp hn hs he (Jump.averaged_many hp hn ho
    ((ReferenceSpatial.kernel ha).output hn.bounds) he)⟩

theorem subsequence (hQ : Laws.Limit Q) (ha : Reference.Approximation Q)
    (hk : Tendsto k atTop atTop) :
    ∃ (φ : ℕ → ℕ) (σ : LineLaw) (P : FieldLaw), StrictMono φ ∧
      Tendsto (fun n => deposition (k (φ n))) atTop (𝓝 P) ∧ Normalized σ P ∧
      Normalized σ Q ∧ Flat.Growth σ ∧ ∀ τ, Agreement σ P Q τ := by
  obtain ⟨ρ,hρ⟩ := stationary_slopes
  obtain ⟨_,_,σ,P,φ,hφ,hl⟩ := Profiles.subsequence hρ hk
  have hb := hl.canonical hρ
  have hp := zoom_normalized hρ hl hb standard_pos
  have hs := Flat.zoom_sublinear standard_pos (Profiles.sublinear hρ hl)
  obtain ⟨hq,he⟩ := agreement_reference hQ ha hp (Spatial.output hρ hl hb standard_pos) hs
  have ht := Spatial.layer_limit hl standard_pos
  rw [ell_standard_sq,ell_standard] at ht
  exact ⟨φ,_,_,hφ,ht,hp,hq,hs,he⟩

theorem directed_landscape (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun n => deposition (k n)) atTop (𝓝 P)) : IsDLLaw P := by
  obtain ⟨Q,hl,hQ,_,ha⟩ := ReferenceCompact.exists_directed_landscape
  obtain ⟨φ,σ,R,hφ,hr,hp,hq,hs,he⟩ := subsequence hQ ha hk
  have h : P = R := tendsto_nhds_unique (ht.comp hφ.tendsto_atTop) hr
  exact h.symm ▸ transfer hp hq hs he hl

theorem compactness (hk : Tendsto k atTop atTop) :
    ∃ (φ : ℕ → ℕ) (P : FieldLaw), StrictMono φ ∧
      Tendsto (fun n => deposition (k (φ n))) atTop (𝓝 P) ∧ IsDLLaw P := by
  obtain ⟨Q,hl,hQ,_,ha⟩ := ReferenceCompact.exists_directed_landscape
  obtain ⟨φ,σ,P,hφ,ht,hp,hq,hs,he⟩ := subsequence hQ ha hk
  exact ⟨φ,P,hφ,ht,transfer hp hq hs he hl⟩

end KPZ.Transition
