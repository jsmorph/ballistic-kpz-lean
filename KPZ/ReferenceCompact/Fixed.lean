module

public import KPZ.ReferenceCompact.Chain

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}
open KPZDirectedLandscape
open scoped Intrinsic
open Intrinsic (Passage)
open KPZDirectedLandscape.FieldProbability
variable {Q : FieldLaw} {L : Set R4up} {δ ε : ℝ} {κ : ℕ → ℕ} {F : Passage}
variable {ι : Type*} {ℓ : Filter ι} {N : ι → ℕ} {Z : ι → Environment}
  {qx : R4up} {V : ι → Vertex} {t₀ t₁ t₂ : ℝ}
variable {γ : ProbabilityMeasure Draw}
open Geodesics
open Profiles (Time)
open Drift (canonicalWidth canonicalWidth_pos)
variable {τ : Time} {f : Track} {g : ℝ → ℝ} {s₁ s₂ : ℝ}

theorem frequent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℕ → Ω → Prop} (hp : ∀ᶠ n in atTop, Except μ C (P n)) :
    Except μ C (fun w => ∃ᶠ n in atTop, P n w) := by
  let S (m : ℕ) : Set Ω := {w | ∀ n ≥ m, ¬ P n w}
  have hm : Monotone S := fun _ _ hab _ hw n hn => hw n (hab.trans hn)
  have he : {w | ¬ ∃ᶠ n in atTop, P n w} = ⋃ m, S m := by
    ext w
    simp only [S,mem_ofPred_eq,mem_iUnion,not_frequently,eventually_atTop]
  unfold Comparison.Endpoint.Except
  rw [he]
  apply le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop hm))
  filter_upwards [hp] with n hn
  apply le_trans (measureReal_mono _ : μ.real (S n) ≤ μ.real {w | ¬ P n w}) hn
  exact fun w hw => hw n le_rfl

theorem Joint.arc_zero (h : Joint κ Q γ) (τ : Time) (x y : ℝ) :
    ∀ᵐ F ∂(Q : Measure Passage), ∃ g, Chain F 0 τ.val x y g := by
  apply h.ae
  obtain ⟨C,hC⟩ := corridor τ x y
  rw [ae_iff,← measureReal_eq_zero_iff (measure_ne_top _ _)]
  apply le_antisymm _ measureReal_nonneg
  have ht := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 1] with u hu
  obtain ⟨R,hR⟩ := hC u hu
  let P (i : ℕ) (w : Draw) := ∃ f, Tracked τ x y R (κ i) (w.1 (κ i)) f
  have hs : ∀ᶠ i in atTop, Except (γ : Measure Draw) (C*exp (-u)) (P i) := by
    filter_upwards [h.diverges.eventually hR] with i hi
    exact hi.pull (h.lattice _)
  apply (frequent hs).eventually
  filter_upwards [h.limit] with w hw hf
  obtain ⟨ns,hn,hp⟩ := exists_seq_forall_of_frequently hf
  choose f hf using hp
  have ha : Approaches atTop κ (fun i => w.1 (κ i)) w.2 := ⟨h.diverges,hw⟩
  exact (ha.comp (hn.mono_left (Ultrafilter.of_le _))).chain (f := f) hf

theorem Joint.fixed (h : Joint κ Q γ) (ht : s₁ < s₂) (x y : ℝ) :
    ∀ᵐ F ∂(Q : Measure Passage), ∃ g, Chain F s₁ s₂ x y g := by
  have he := h.arc_zero ⟨s₂-s₁,sub_pos.mpr ht⟩ x y
  filter_upwards [(h.translation 0 s₁).quasiMeasurePreserving.ae he] with F hF
  obtain ⟨g,hg⟩ := hF
  exact ⟨_,hg.shift⟩

end
end KPZ.ReferenceCompact
