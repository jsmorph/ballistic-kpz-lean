module

public import KPZ.ObservedPaths.Conditional

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

variable {X : Type*} [MeasurableSpace X] {P : X → Prices}
  {G : Finset (Cut N)}
  {D : X × Observation N → (G → ℤ) → ℕ → Prop}

def observedData (P : X → Prices) (N : ℝ≥0) (p : X × Timeline) : X × Observation N :=
  (p.1, record (P p.1) N p.2)

theorem Exterior.measurable (hP : Exterior P) (N : ℝ≥0) : Measurable (observedData P N) :=
  measurable_fst.prodMk ((hP.comp measurable_fst).measurable_record measurable_snd N)

def event (P : X → Prices) (G : Finset (Cut N))
    (D : X × Observation N → (G → ℤ) → ℕ → Prop) : Set (X × Timeline) :=
  {p | Avoiding (P p.1) G (D (observedData P N p)) p.2}

theorem measurable_event (hP : Exterior P)
    (hD : ∀ z k, MeasurableSet {a | D a z k}) : MeasurableSet (event P G D) :=
  (hP.comp measurable_fst).avoiding (D := fun p => D (observedData P N p)) measurable_snd
    (fun z k => hP.measurable N (hD z k))

/-- After conditioning on all exterior data and all encountered decisions,
the probability of satisfying a monotone prescription while avoiding the
leftmost optimizer is bounded by its ordinary fresh-clock probability. -/
theorem exterior_comparison (μ : Measure X) [IsProbabilityMeasure μ] (hP : Exterior P)
    (hD : ∀ z k, MeasurableSet {a | D a z k}) (hm : ∀ a z, Monotone (D a z)) :
    condLExp (MeasurableSpace.comap (observedData P N) inferInstance) (μ.prod process)
      ((event P G D).indicator 1) ≤ᵐ[μ.prod process]
        fun p => fresh G (D (observedData P N p)) := by
  have hr := hP.measurable N
  have he := measurable_event hP hD
  refine conditional hr he (measurable_fresh hD) ?_
  intro H hH
  have hu : Measurable (fun p => fresh G (D (observedData P N p))) :=
    (measurable_fresh hD).comp hr
  rw [Measure.prod_apply (he.inter (hr hH)),← lintegral_indicator (hr hH),
    lintegral_prod _ (hu.indicator (hr hH)).aemeasurable]
  apply lintegral_mono
  intro x
  have hx : Measurable (fun a : Observation N => (x,a)) := measurable_prodMk_left
  have ht := integrated (P x) (hx hH) (G := G) (D := D ∘ Prod.mk x)
    (fun z k => hx (hD z k)) (fun a => hm _)
  rw [← lintegral_indicator (measurable_record (P x) N (hx hH))] at ht
  refine ht.trans ?_
  apply lintegral_mono
  intro ξ
  dsimp only
  by_cases h : observedData P N (x,ξ) ∈ H
  · rw [Set.indicator_of_mem (show ξ ∈ _ from h),Set.indicator_of_mem (show (x,ξ) ∈ observedData P N ⁻¹' H from h)]
    exact le_rfl
  rw [Set.indicator_of_notMem (show ξ ∉ _ from h)]
  exact bot_le

def prescription (S : X × Observation N → G → Set ℤ)
    (b : X × Observation N → ℝ) (a : X × Observation N) (z : G → ℤ) (k : ℕ) :=
  (∀ i, z i ∈ S a i) ∧ b a ≤ k

/-- Lemma 22.1 for a finite list of deterministic cuts.  The allowed sites
at each cut and the lower score bound may depend on all the observed data. -/
theorem lemma_22_1 (μ : Measure X) [IsProbabilityMeasure μ] (hP : Exterior P)
    (S : X × Observation N → G → Set ℤ) (b : X × Observation N → ℝ)
    (hS : ∀ i y, MeasurableSet {a | y ∈ S a i}) (hb : Measurable b) :
    condLExp (MeasurableSpace.comap (observedData P N) inferInstance) (μ.prod process)
      ((event P G (prescription S b)).indicator 1) ≤ᵐ[μ.prod process]
        fun p => fresh G (prescription S b (observedData P N p)) := by
  apply exterior_comparison μ hP
  · intro z k
    simp only [prescription,Set.ofPred_and,Set.ofPred_forall]
    exact (MeasurableSet.iInter fun i => hS i _).inter (measurableSet_le hb measurable_const)
  exact fun _ _ _ _ h hk => ⟨hk.1,hk.2.trans (Nat.cast_le.mpr h)⟩

end
end KPZ.ObservedPaths
