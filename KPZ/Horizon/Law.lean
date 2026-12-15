module

public import KPZ.Horizon.Limits

@[expose] public section

namespace KPZ.Horizon

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference
open Profiles hiding position
open KPZDirectedLandscape Intrinsic Drift Set

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {a b p : ℝ} {u : World}
  {γ : ProbabilityMeasure Realization} {N κ : ℕ → ℕ}

def seedLaw (σ : LineLaw) := (iid (expMeasure 1)).prod (σ : Measure Line)

instance (σ : LineLaw) : IsProbabilityMeasure (seedLaw σ) := by
  unfold seedLaw
  infer_instance

def world (σ : LineLaw) (γ : ProbabilityMeasure Realization) :=
  ((seedLaw σ).prod (seedLaw σ)).prod (γ : Measure Realization)

instance (σ : LineLaw) (γ : ProbabilityMeasure Realization) :
    IsProbabilityMeasure (world σ γ) := by unfold world; infer_instance

theorem first_law (σ : LineLaw) (γ : ProbabilityMeasure Realization) :
    MeasurePreserving first (world σ γ) (draws σ γ) :=
  (measurePreserving_fst (μ := seedLaw σ) (ν := seedLaw σ)).prod (MeasurePreserving.id _)

theorem source_law (h : Coupled Q τ γ κ) (σ : LineLaw) :
    MeasurePreserving source (world σ γ) ((σ.prod σ).prod Q : Measure Source) := by
  have hh : MeasurePreserving Prod.snd (seedLaw σ) (σ : Measure Line) := measurePreserving_snd
  exact (hh.prod hh).prod h.landscape

theorem lattice_law (h : Coupled Q τ γ κ) (hb : Brownian.Law σ 2) (a b : ℝ) {n : ℕ}
    (hn : 0 < n) :
    MeasurePreserving (lattice a b n) (world σ γ) (doubleLaw (rate a n) (rate b n)) :=
  ((sample_law hb (rate a n) (by positivity : (0:ℝ) < 2*n)).prod
    (sample_law hb (rate b n) (by positivity : (0:ℝ) < 2*n))).prod (h.lattice n)

theorem good_seed (hb : Brownian.Law σ 2) (hs : Flat.Growth σ) :
    ∀ᵐ v ∂seedLaw σ, Good v := by
  unfold seedLaw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae regular_ae,
    Measure.quasiMeasurePreserving_snd.ae ((pinned hb).and hs)] with v hv hf
  exact ⟨hv,hf.1,hf.2⟩

theorem kernel_subseq (h : KernelLimit τ u.2.1 u.2.2 κ)
    (hN : Tendsto N atTop atTop) : KernelLimit τ u.2.1 u.2.2 (κ ∘ N) := by
  intro y k i r hk hi
  exact h y (N ∘ k) i r (hN.comp hk) hi

theorem world_limits (h : Coupled Q τ γ κ) (hn : Normalized σ Q)
    (hs : Flat.Growth σ) (hab : a < b) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ ∀ᵐ u ∂world σ γ,
      Tendsto (fun j => start (N j) (lattice a b (N j) u)) atTop
        (𝓝 (readBoth (pair a b (source u).1))) ∧
      Tendsto (fun j => finish τ (N j) (lattice a b (N j) u)) atTop
        (𝓝 (readBoth (advance τ a b (source u)))) := by
  obtain ⟨k,hk,he⟩ := common_subsequence h hn hs a b
  have hN := h.diverges.comp hk
  have hv : ∀ᵐ v ∂(seedLaw σ).prod (seedLaw σ), Good v.1 ∧ Good v.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (good_seed hn.brownian hs)).and
      (Measure.quasiMeasurePreserving_snd.ae (good_seed hn.brownian hs))
  obtain ⟨η,hη,hc⟩ := hn.coercivity
  have hf := h.landscape.quasiMeasurePreserving.ae
    (hn.field.reversal.quasiMeasurePreserving.ae hc)
  refine ⟨κ ∘ k,hN,?_⟩
  unfold world
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv,
      Measure.quasiMeasurePreserving_snd.ae (h.limit.and hf),
      (first_law σ γ).quasiMeasurePreserving.ae he] with u hu hz ht
  obtain ⟨h₁,h₂⟩ := hu
  obtain ⟨B,K,hK,hB⟩ := Drift.linear (pair_sublinear hab h₁.small h₂.small)
    (linearDrift_lipschitz (p := b) (A := ⟨|b|,abs_nonneg b⟩) le_rfl)
  rw [sub_add_cancel] at hB
  exact ⟨start_limit hab h₁ h₂ hN,finish_limit hab h₁ h₂ hN (kernel_subseq hz.1 hk)
    (Drift.localize τ hz.2 hη hK hB) ht.1 ht.2.1 ht.2.2⟩

end
end KPZ.Horizon
