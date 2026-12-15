module

public import KPZ.ShortRows.Pair

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates

theorem all_good {X I : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [Fintype I] {G : I → Set X} {ε : ℝ} (h : ∀ i, μ.real (G i)ᶜ ≤ ε) :
    μ.real {x | ∀ i, x ∈ G i}ᶜ ≤ (Fintype.card I:ℝ)*ε := by
  have he : {x | ∀ i, x ∈ G i}ᶜ = ⋃ i, (G i)ᶜ := by ext; simp
  rw [he]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

namespace Sampler

variable {C ε : ℝ} {J : Type} [Fintype J] {ops : J → Operation C}
  (a : Sampler ops Finset.univ) {R U : Set Tile}

def draws (j : J) (p : Input × a.X) : Input × Noise := (p.1,a.draw j p.2)

theorem draws_law (j : J) : MeasurePreserving (a.draws j) (law.prod a.μ) (law.prod noiseLaw) :=
  (MeasurePreserving.id law).prod (a.marginal j (Finset.mem_univ j))

def trial (G : J → Set Input) : Set (Input × a.X) :=
  {p | ∀ j, (ops j).add.act (a.draws j p) ∈ G j}

def pass (G : J → Set Input) : Set Input :=
  {y | 1/2 ≤ a.μ.real (Prod.mk y ⁻¹' a.trial G)}

variable {G : J → Set Input}

theorem trial_measurable (hm : ∀ j, MeasurableSet (G j)) : MeasurableSet (a.trial G) := by
  unfold trial
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    (hm j).preimage ((ops j).add.measurable.comp (a.draws_law j).measurable)

theorem pass_measurable (hm : ∀ j, MeasurableSet (G j)) : MeasurableSet (a.pass G) :=
  measurableSet_le measurable_const
    (measurable_measure_prodMk_left (ν := a.μ) (a.trial_measurable hm)).ennreal_toReal

theorem pass_depends (hu : ∀ j, (ops j).region ⊆ R) (hg : ∀ j, Depends R (G j)) :
    Depends R (a.pass G) := by
  intro y z h
  have he : Prod.mk y ⁻¹' a.trial G = Prod.mk z ⁻¹' a.trial G :=
    Set.ext fun v => forall_congr' fun j => hg j ((ops j).add.reads_on (hu j) h (a.draw j v))
  exact iff_of_eq (congrArg (fun V => 1/2 ≤ a.μ.real V) he)

theorem trial_bound (hm : ∀ j, MeasurableSet (G j))
    (hf : ∀ j, (law.prod noiseLaw).real ((ops j).add.act ⁻¹' (G j)ᶜ) ≤ ε) :
    (law.prod a.μ).real (a.trial G)ᶜ ≤ Fintype.card J*ε := by
  apply all_good (G := fun j => a.draws j ⁻¹' ((ops j).add.act ⁻¹' G j))
  intro j
  rw [← Set.preimage_compl,← Set.preimage_compl,(a.draws_law j).measureReal_preimage
    (((hm j).compl.preimage (ops j).add.measurable).nullMeasurableSet)]
  exact hf j

theorem pass_bound (hm : ∀ j, MeasurableSet (G j))
    (hf : ∀ j, (law.prod noiseLaw).real ((ops j).add.act ⁻¹' (G j)ᶜ) ≤ ε) :
    law.real (a.pass G)ᶜ ≤ 2*(Fintype.card J*ε) := by
  have ht := a.trial_measurable hm
  let f := fun y => a.μ (Prod.mk y ⁻¹' (a.trial G)ᶜ)
  have h : Measurable f := measurable_measure_prodMk_left ht.compl
  have hs : (a.pass G)ᶜ ⊆ {x | ENNReal.ofReal (1/2) ≤ f x} := by
    intro x hx
    have he : a.μ.real (Prod.mk x ⁻¹' a.trial G) < 1/2 := lt_of_not_ge hx
    have hg : 1/2 ≤ (f x).toReal := by
      change _ ≤ a.μ.real (Prod.mk x ⁻¹' (a.trial G)ᶜ)
      rw [Set.preimage_compl,probReal_compl_eq_one_sub (ht.preimage measurable_prodMk_left)]
      linarith
    exact (ENNReal.ofReal_le_ofReal hg).trans ENNReal.ofReal_toReal_le
  have hb := mul_meas_ge_le_lintegral₀ (μ := law) h.aemeasurable (ENNReal.ofReal (1/2))
  change _ ≤ ∫⁻ x, a.μ (Prod.mk x ⁻¹' (a.trial G)ᶜ) ∂law at hb
  rw [← Measure.prod_apply ht.compl] at hb
  have hd := ENNReal.toReal_mono (measure_ne_top _ _) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] at hd
  have he := hd.trans (a.trial_bound hm hf)
  refine (measureReal_mono hs).trans ?_
  unfold Measure.real
  linarith

def ok (p : Input × a.X) : Prop :=
  ∀ j, p.1 ≤ (ops j).add.act (a.draws j p) ∧
    (ops j).add.act (a.draws j p) ∈ (ops j).event ∧ Regular ((ops j).add.act (a.draws j p))

theorem ok_ae (h : ∀ j, MeasurableSet (ops j).event) : ∀ᵐ p ∂law.prod a.μ, a.ok p := by
  refine ae_all_iff.mpr fun j => ?_
  let ha := (ops j).add
  have hu := (Measure.absolutelyContinuous_of_le (ops j).density).trans
    Measure.smul_absolutelyContinuous
  have hv : QuasiMeasurePreserving ha.act (law.prod noiseLaw) law :=
    ⟨ha.measurable.aemeasurable,hu⟩
  exact (a.draws_law j).quasiMeasurePreserving.ae
    (ha.order.and ((ha.success (h j)).and (hv.ae regular)))

theorem both_ok (h : ∀ j, MeasurableSet (ops j).event) :
    ∀ᵐ p ∂freshLaw, ∀ᵐ t ∂a.μ.prod a.μ, ∀ b : Bool, a.ok (pick b p,pick b t) := by
  apply Measure.ae_ae_of_ae_prod (p := fun q : Pair × a.X × a.X =>
    ∀ b, a.ok (pick b q.1,pick b q.2))
  refine ae_all_iff.mpr fun b => ?_
  exact ((pick_law (μ := law) b).prod (pick_law (μ := a.μ) b)).quasiMeasurePreserving.ae
    (a.ok_ae h)

def chance (n : ℕ) : ℝ := (((2:ℝ)^n)^2)⁻¹*(1/4)

theorem chance_pos (n : ℕ) : 0 < chance n := by unfold chance; positivity

theorem probability (hu : ∀ j, (ops j).region ⊆ U) (hr : U ⊆ R)
    {D : ℝ} (hd : (C^Fintype.card J)^2 ≤ D)
    {n : ℕ} (hn : Fintype.card J ≤ n) (hm : ∀ j, MeasurableSet (G j))
    {p : Pair} (hp : ∀ b, pick b p ∈ a.pass G) {E : Set Pair}
    (hs : ∀ᵐ t ∂a.μ.prod a.μ, (∀ b, (pick b p,pick b t) ∈ a.trial G) →
      ∃ I, a.joint I (p,t) ∈ E) :
    chance n ≤ (a.modify hu hr hd).ν.real {z | (a.modify hu hr hd).act (p,z) ∈ E} := by
  let H (b : Bool) := Prod.mk (pick b p) ⁻¹' a.trial G
  have hH (b : Bool) : MeasurableSet (H b) :=
    (a.trial_measurable hm).preimage measurable_prodMk_left
  have ht : ∀ᵐ t ∂a.μ.prod a.μ, t ∈ H false ×ˢ H true →
      ∃ I, (a.modify hu hr hd).act (p,t,I) ∈ E := by
    filter_upwards [hs] with t ht h
    exact ht fun b => by cases b; exact h.1; exact h.2
  refine le_trans ?_ (Random.chance (E := {z | (a.modify hu hr hd).act (p,z) ∈ E})
    ((hH false).prod (hH true)) ht)
  unfold chance Measure.real Plans
  rw [Fintype.card_prod,Fintype.card_finset,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← sq,Measure.prod_prod,ENNReal.toReal_mul]
  refine mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) _)) ?_ (by norm_num) (by positivity)
  rw [show (1:ℝ)/4 = 1/2*(1/2) by norm_num]
  exact mul_le_mul (hp false) (hp true) (by norm_num) ENNReal.toReal_nonneg

end Sampler

end
end KPZ.ShortRows
