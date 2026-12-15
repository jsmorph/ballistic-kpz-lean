module

public import KPZ.Horizon.Read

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

def Readout (τ : Time) (p : ℝ) (N : ℕ → ℕ) (v : Draw) : Prop :=
  ∀ y : ℚ, Tendsto (fun j => valueAt p τ.val y v.1.1 v.1.2 v.2.1 (N j)) atTop
    (𝓝 ((limitPair τ p (limiting v)).2 y))

theorem Readout.comp {v : Draw} (h : Readout τ p N v) (hk : Tendsto κ atTop atTop) :
    Readout τ p (N ∘ κ) v := fun y => (h y).comp hk

theorem Readout.bound {v : Draw} (h : Readout τ p N v) (y : ℚ) :
    ∃ C, ∀ᶠ j in atTop, valueAt p τ.val y v.1.1 v.1.2 v.2.1 (N j) ≤ C :=
  ⟨_,((h y).eventually_lt_const (lt_add_one _)).mono fun _ hx => hx.le⟩

theorem start_limit (hab : a < b) (h₁ : Good u.1.1) (h₂ : Good u.1.2)
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => start (N j) (lattice a b (N j) u)) atTop
      (𝓝 (readBoth (pair a b (source u).1))) := by
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun q => ?_) (tendsto_pi_nhds.mpr fun q => ?_)
  · exact h₁.input_limit a hN (i := site q ∘ N) ((site_limit q).comp hN)
  exact pinned_limit hab h₁ h₂ hN (i := site q ∘ N) ((site_limit q).comp hN)

theorem finish_limit (hab : a < b) (h₁ : Good u.1.1) (h₂ : Good u.1.2)
    (hN : Tendsto N atTop atTop) (hF : KernelLimit τ u.2.1 u.2.2 N)
    (hl : localized τ ((pair a b (lines u.1)).2,u.2.2))
    (ha : Readout τ a N (first u)) (hp : Readout τ (b+1) N (first u))
    (hm : Readout τ (b-1) N (first u)) :
    Tendsto (fun j => finish τ (N j) (lattice a b (N j) u)) atTop
      (𝓝 (readBoth (advance τ a b (source u)))) := by
  have hit (y : ℚ) := output_limit hab h₁ h₂ hN hF hl (hp.bound y) (hm.bound y)
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun q => ?_) (tendsto_pi_nhds.mpr fun q => ?_)
  · have ht := (ha q).sub (ha 0)
    change Tendsto (fun i => (finish τ (N i) (lattice a b (N i) u)).1 q) _ _
    simp only [finish_fst,Flat.readLine,update_eval]
    simp only [limitPair,Function.comp_apply,readBoth,Prod.map,Flat.along,Flat.readLine,
      Rat.cast_zero] at ht
    exact ht
  have ht := (hit q).sub (hit 0)
  change Tendsto (fun i => (finish τ (N i) (lattice a b (N i) u)).2 q) _ _
  simp only [finish_snd,Flat.readLine,update_eval]
  rw [Rat.cast_zero] at ht
  exact ht

theorem subsequence (h : Coupled Q τ γ κ) (hn : Normalized σ Q) (hs : Flat.Growth σ)
    (p : ℝ) (hN : Tendsto N atTop atTop) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᵐ v ∂draws σ γ, Readout τ p (κ ∘ N ∘ k) v := by
  obtain ⟨k,hk,he⟩ := Reference.diagonal (μ := draws σ γ)
    (X := fun j v => (Reference.observe τ.val (κ (N j)) (discrete p (κ (N j)) v)).2)
    (Y := fun v => (limitPair τ p (limiting v)).2)
    (fun y => (h.output hn.brownian hs hn.field hn.coercivity p y).comp hN)
  refine ⟨k,hk.tendsto_atTop,he.mono fun v hv y => ?_⟩
  exact tendsto_pi_nhds.mp hv y

theorem common_subsequence (h : Coupled Q τ γ κ) (hn : Normalized σ Q)
    (hs : Flat.Growth σ) (a b : ℝ) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᵐ v ∂draws σ γ,
      Readout τ a (κ ∘ k) v ∧ Readout τ (b+1) (κ ∘ k) v ∧ Readout τ (b-1) (κ ∘ k) v := by
  obtain ⟨i,hi,ha⟩ := subsequence h hn hs a tendsto_id
  obtain ⟨j,hj,hp⟩ := subsequence h hn hs (b+1) hi
  obtain ⟨k,hk,hm⟩ := subsequence h hn hs (b-1) (hi.comp hj)
  refine ⟨i ∘ j ∘ k,hi.comp (hj.comp hk),?_⟩
  filter_upwards [ha,hp,hm] with v h₁ h₂ h₃
  exact ⟨h₁.comp (hj.comp hk),h₂.comp hk,h₃⟩

end
end KPZ.Horizon
