module

public import KPZ.Response.OfferComposition
public import KPZ.Response.PriceStability
public import KPZ.PointScore

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {Ω Ω' : Type*}

theorem measurable_unreachable (i j : ℤ) :
    MeasurableSet {ω | passageScore i j ω = ⊥} := by
  have he : {ω | passageScore i j ω = ⊥} =
      (⋃ k : ℕ, {ω | passageScore i j ω = ↑k})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_compl_iff,Set.mem_iUnion]
    rw [← not_iff_not,not_not]
    exact WithBot.ne_bot_iff_exists.trans (exists_congr fun _ => eq_comm)
  rw [he]
  exact (MeasurableSet.iUnion (passageScore_measurable i j)).compl

theorem measurable_score (i j : ℤ) :
    Measurable (fun ω => (↑((passageScore i j ω).unbotD 0) : ℝ)) := by
  let : MeasurableSpace (WithBot ℕ) := ⊤
  have h : Measurable (passageScore i j) := by
    apply measurable_to_countable'
    intro x
    cases x using WithBot.recBotCoe with
    | bot => exact measurable_unreachable i j
    | coe k => exact passageScore_measurable i j k
  have h' : Measurable (fun x : WithBot ℕ => (↑(x.unbotD 0) : ℝ)) := measurable_from_top
  exact h'.comp h

theorem score_integrable (t : ℝ≥0) (i j : ℤ) :
    Integrable (fun ω => (↑((passageScore i j ω).unbotD 0) : ℝ)) (clocks t) := by
  apply (seed_integrable t i).mono' (measurable_score i j).aestronglyMeasurable
  filter_upwards [finite_depth t] with ω hd
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Nat.cast_le]
  cases h : passageScore i j ω using WithBot.recBotCoe with
  | bot => simp
  | coe k => exact (passageScore_eq.mp h).le_seed (hd i)

/-- The vertical competitor at `i` fills entries for unreachable initial sites. -/
def candidate (F : ℤ → Ω → ℝ) (i j : ℤ) (p : Ω × Slice) :=
  if passageScore i j (reverse p.2) = ⊥ then F i p.1
  else F j p.1 + (↑((passageScore i j (reverse p.2)).unbotD 0) : ℝ)

/-- Restrict the initial sites to distance `R` from `i`, with no restriction on the path. -/
def initialOutput (F : ℤ → Ω → ℝ) (t : ℝ≥0) (R : ℕ) (i : ℤ) : Ω × Slice → ℝ :=
  pricedMax (candidate F i) (window i R) ⟨i,by simp⟩ (fun _ => -(speed*t))

variable [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {F : ℤ → Ω → ℝ} {G : ℤ → Ω' → ℝ} {R r : ℕ} {ε : ℝ}

theorem candidate_integrable (hF : ∀ i, Integrable (F i) μ) (t : ℝ≥0) (i j : ℤ) :
    Integrable (candidate F i j) (μ.prod (clocks t)) := by
  have h := ((reverse_clocks t).integrable_comp_of_integrable (score_integrable t i j)).comp_snd μ
  have hs : MeasurableSet {p : Ω × Slice | passageScore i j (reverse p.2) = ⊥} :=
    (measurable_unreachable i j).preimage ((reverse_clocks t).measurable.comp measurable_snd)
  exact Integrable.piecewise hs.nullMeasurableSet ((hF i).comp_fst _).integrableOn
    (((hF j).comp_fst _).add h).integrableOn

theorem initialOutput_integrable (hF : ∀ i, Integrable (F i) μ) (t : ℝ≥0) (R : ℕ) (i : ℤ) :
    Integrable (initialOutput F t R i) (μ.prod (clocks t)) :=
  pricedMax_integrable (candidate_integrable hF t i) _ _

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem sameOffers_singleton {i : ℤ} (hi : i ∈ window 0 R) :
    SameOffers μ F ν G R (F i) (G i) := by
  refine ⟨{i},Finset.singleton_subset_iff.mpr hi,Finset.singleton_nonempty _,fun _ => 0,?_,?_⟩
  all_goals
    exact Eventually.of_forall fun _ => by simp [pricedMax]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem sameOffers_initialOutput (t : ℝ≥0) (ω : Slice) {i : ℤ} (hi : i ∈ window 0 r)
    {D : ℕ} (hR : r+D ≤ R) :
    SameOffers μ F ν G R (fun x => initialOutput F t D i (x,ω))
      (fun u => initialOutput G t D i (u,ω)) := by
  apply sameOffers_pricedMax (X := fun j x => candidate F i j (x,ω))
    (U := fun j u => candidate G i j (u,ω)) (I := window i D) ⟨i,by simp⟩
    (fun _ => -(speed*t))
  intro j hj
  simp only [candidate]
  by_cases he : passageScore i j (reverse ω) = ⊥
  · simp only [he,↓reduceIte]
    exact sameOffers_singleton (by rw [mem_window] at hi ⊢; omega)
  · simp only [ite_eq_right he]
    have hj' : j ∈ window 0 R := by
      rw [mem_window] at hi hj ⊢
      omega
    exact (sameOffers_singleton hj').add_const _

theorem PriceComparison.initialOutput (h : PriceComparison μ F ν G R ε)
    (t : ℝ≥0) {D : ℕ} (hR : r+D ≤ R) :
    PriceComparison (μ.prod (clocks t)) (initialOutput F t D)
      (ν.prod (clocks t)) (initialOutput G t D) r ε :=
  h.evolve (initialOutput_integrable h.left t D) (initialOutput_integrable h.right t D)
    (Eventually.of_forall fun ω _ hi => sameOffers_initialOutput t ω hi hR)

end Response

end
end KPZ
