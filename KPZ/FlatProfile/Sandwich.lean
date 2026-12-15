module

public import KPZ.FlatProfile.Units
public import KPZ.Spatial.Compact

@[expose] public section

namespace KPZ.FlatProfile

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Profiles Calibration Fields Interpolation Intrinsic Intervals Geodesics KPZDirectedLandscape
noncomputable section

variable {n m : ℕ} {w α R δ : ℝ} {η : Timeline} {P : FieldLaw}
  {W A : ℕ → ℝ} {k : ℕ → ℕ}


abbrev Triple := Passage × Line × Line

def Between (a b c : Triple) : Prop :=
  a.1 = b.1 ∧ b.1 = c.1 ∧ ∀ x,
    (a.2.1 x ≤ b.2.1 x ∧ b.2.1 x ≤ c.2.1 x) ∧
    (a.2.2 x ≤ b.2.2 x ∧ b.2.2 x ≤ c.2.2 x)

@[fun_prop] theorem measurable_limit : Measurable limit :=
  measurable_id.prodMk ((Transition.measurable_output _ _).prodMk
    (PointSource.continuous_parabolic.comp (Flat.continuous_row _)).measurable)

private theorem squeeze_line {f g h : ℕ → Line} {l : Line}
    (hf : Tendsto f atTop (𝓝 l)) (hh : Tendsto h atTop (𝓝 l))
    (hfg : ∀ n x, f n x ≤ g n x ∧ g n x ≤ h n x) : Tendsto g atTop (𝓝 l) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn] at hf hh ⊢
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hf K hK) ε hε,
    Metric.tendstoUniformlyOn_iff.mp (hh K hK) ε hε] with n hn hn'
  intro x hx
  rw [Real.dist_eq,abs_lt]
  have h₁ := abs_lt.mp ((Real.dist_eq _ _) ▸ hn x hx : |l x - f n x| < ε)
  have h₂ := abs_lt.mp ((Real.dist_eq _ _) ▸ hn' x hx : |l x - h n x| < ε)
  obtain ⟨ha,hb⟩ := hfg n x
  constructor <;> linarith

private def enclosing (C : Set Triple) : Set (Triple × Triple) :=
  {p | ∃ b ∈ C, Between p.1 b p.2}

private theorem enclosing_mem {C : Set Triple} (hc : IsClosed C) {p : Triple × Triple}
    (ha : p.1 = limit p.1.1) (hb : p.2 = limit p.2.1)
    (h : p ∈ closure (enclosing C)) : p.1 ∈ C := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp h
  choose b hm he using hx
  have hp : p.1.1 = p.2.1 := tendsto_nhds_unique
    (ht.fst_nhds.fst_nhds.congr fun n => (he n).1.trans (he n).2.1) ht.snd_nhds.fst_nhds
  have hl : p.2 = p.1 := hb.trans ((congrArg limit hp.symm).trans ha.symm)
  have hr := ht.snd_nhds
  rw [hl] at hr
  refine hc.mem_of_tendsto (f := b) (show Tendsto b atTop (𝓝 p.1) from ?_) (Eventually.of_forall hm)
  exact (ht.fst_nhds.fst_nhds.congr fun n => (he n).1).prodMk_nhds
    ((squeeze_line ht.fst_nhds.snd_nhds.fst_nhds hr.snd_nhds.fst_nhds (fun n y => ((he n).2.2 y).1)).prodMk_nhds
      (squeeze_line ht.fst_nhds.snd_nhds.snd_nhds hr.snd_nhds.snd_nhds fun n y => ((he n).2.2 y).2))

theorem sandwich {L M U : ℝ≥0 → Timeline → Triple}
    (hl : TendstoInDistribution L atTop limit (fun _ => process) (P : Measure Passage))
    (hu : TendstoInDistribution U atTop limit (fun _ => process) (P : Measure Passage))
    (hm : ∀ t, AEMeasurable (M t) process)
    (he : ∀ᶠ t in atTop, ∀ᵐ η ∂process, Between (L t η) (M t η) (U t η)) :
    TendstoInDistribution M atTop limit (fun _ => process) (P : Measure Passage) := by
  refine ⟨hm,hl.aemeasurable_limit,?_⟩
  apply tendsto_of_subseq_tendsto
  intro t ht
  let X j η := (L (t j) η,U (t j) η)
  have hx (j : ℕ) : AEMeasurable (X j) process :=
    (hl.forall_aemeasurable _).prodMk (hu.forall_aemeasurable _)
  let Z j : ProbabilityMeasure (Triple × Triple) :=
    ⟨process.map (X j),(Measure.isProbabilityMeasure_map_iff (hx j)).mpr inferInstance⟩
  obtain ⟨Q,k,hk,hq,hf,hg⟩ := Spatial.joint_subsequence (P := Z)
    (hl.tendsto.comp ht) (hu.tendsto.comp ht)
    (fun j => ⟨measurable_fst,AEMeasurable.map_map_of_aemeasurable
      measurable_fst.aemeasurable (hx j)⟩)
    (fun j => ⟨measurable_snd,AEMeasurable.map_map_of_aemeasurable
      measurable_snd.aemeasurable (hx j)⟩)
  have hs : ∀ᵐ p ∂(P : Measure Passage).map limit, p = limit p.1 := by
    apply (ae_map_iff measurable_limit.aemeasurable
      (measurableSet_eq_fun measurable_id (measurable_limit.comp measurable_fst))).mpr
    exact Eventually.of_forall fun _ => rfl
  refine ⟨k,tendsto_of_forall_isClosed_limsup_le' fun C hc => ?_⟩
  refine le_trans ?_ ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hq
    (isClosed_closure (s := enclosing C))).trans ?_)
  · refine limsup_le_limsup ?_
    filter_upwards [(ht.comp hk.tendsto_atTop).eventually he] with j hj
    change process.map (M (t (k j))) C ≤ process.map (X (k j)) (closure (enclosing C))
    rw [Measure.map_apply_of_aemeasurable (hm _) hc.measurableSet,
      Measure.map_apply_of_aemeasurable (hx _) isClosed_closure.measurableSet]
    apply measure_mono_ae
    filter_upwards [hj] with η hη
    exact fun h => subset_closure ⟨_,h,hη⟩
  · change (Q : Measure (Triple × Triple)) (closure (enclosing C)) ≤
      (P : Measure Passage).map limit C
    have hf' := hf.quasiMeasurePreserving.ae hs
    have hg' := hg.quasiMeasurePreserving.ae hs
    rw [show (P : Measure Passage).map limit = (Q : Measure (Triple × Triple)).map Prod.fst
      from hf.map_eq.symm,Measure.map_apply measurable_fst hc.measurableSet]
    apply measure_mono_ae
    filter_upwards [hf',hg'] with p ha hb
    exact enclosing_mem hc ha hb

end

end KPZ.FlatProfile
