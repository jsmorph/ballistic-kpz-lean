module

public import KPZ.ClockPath.Poisson
public import KPZ.Response.ClockSwap

@[expose] public section

namespace KPZ.ClockPath

open Intervals MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section

open Response.Coordinates

def binsOf (x : ClockPath.Sample) (k : Tile) (n : ℕ) (j : Fin (2^n)) : ℕ :=
  x k.2 (bin k.1 n j).2.toNNReal - x k.2 (bin k.1 n j).1.toNNReal

@[fun_prop] theorem measurable_binsOf : Measurable binsOf := by
  unfold binsOf
  fun_prop

def reconstruct (x : ClockPath.Sample) := timeline (binsOf x)

@[fun_prop] theorem measurable_reconstruct : Measurable reconstruct :=
  measurable_timeline.comp measurable_binsOf

private theorem positive_bins : ∀ᵐ ξ ∂process, ∀ k : Tile, 0 ≤ k.1 →
    binsOf (sample count ξ) k = observe ξ k := by
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => ?_
  suffices ∀ᵐ ξ ∂process, ∀ n j, binsOf (sample count ξ) k n j = observe ξ k n j by
    filter_upwards [this] with ξ h using funext fun n => funext (h n)
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun j => ?_
  have hl : 0 ≤ (bin k.1 n j).1 := by
    have h := (date_mono k.1 n).monotone (Nat.zero_le j.val)
    rw [date_start] at h
    exact (Int.cast_nonneg hk).trans h
  have hs : (bin k.1 n j).1 ≤ (bin k.1 n j).2 := (bins_positive n (k.1,j)).le
  have he := increment k.2 (Real.toNNReal_mono hs)
  simp only [Real.coe_toNNReal _ hl,Real.coe_toNNReal _ (hl.trans hs),Prod.mk.eta] at he
  exact he

private theorem history_eq {ξ η : Timeline}
    (he : ∀ q : ℚ, 0 < (q:ℝ) → ξ (0,q) = η (0,q)) (t : ℝ) :
    history t ξ = history t η := by
  rcases le_or_gt t 0 with ht|ht
  · rw [history_zero ht,history_zero ht]
  funext B
  have h : (fun w => 0 < t ∧ Settles t ξ B w) = fun w => 0 < t ∧ Settles t η B w := by
    funext w
    apply propext
    unfold Settles
    constructor <;> rintro ⟨h,q,hq,hw⟩ <;> refine ⟨h,q,hq,fun p hp => ?_⟩
    · rw [← he p (ht.trans hp.1),hw p hp]
    · rw [he p (ht.trans hp.1),hw p hp]
  let pick (P : History → Prop) : History := by
    classical
    exact if h : ∃ w, P w then h.choose else []
  exact congrArg pick h

private theorem timeline_eq {x y : Input} (h : ∀ k : Tile, 0 ≤ k.1 → x k = y k) (t : ℝ) :
    history t (timeline x) = history t (timeline y) := by
  apply history_eq _ t
  intro q _
  funext B
  exact local_read fun m hm _ i _ => h (m,i) (by simpa using hm)

theorem reconstruct_count : ∀ᵐ ξ ∂process, ∀ t, history t (reconstruct (sample count ξ)) =
    history t ξ := by
  filter_upwards [positive_bins,ae_all_iff.mpr fun q : ℚ => read_observe 0 q] with ξ hb hr t
  exact (timeline_eq hb t).trans (history_eq (fun q _ => hr q) t)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℤ → ℝ≥0 → Ω → ℕ}

private def past : Set Tile := {k | k.1 < 0}

private def complete (p : ClockPath.Sample × Input) := fill past (binsOf p.1) p.2

private theorem complete_law :
    MeasurePreserving complete ((process.map (sample count)).prod law) law := by
  have hc : MeasurePreserving (sample count) process (process.map (sample count)) :=
    ⟨poisson_count.measurable_sample,rfl⟩
  have he := hc.prod (MeasurePreserving.id law)
  have hg := measurePreserving_fst.comp ((swap_law past).comp
    (observe_law.prod (MeasurePreserving.id law)))
  have hm : Measurable complete := fill_measurable _ (measurable_binsOf.comp measurable_fst)
    measurable_snd
  refine ⟨hm,?_⟩
  rw [← he.map_eq,Measure.map_map hm he.measurable]
  refine Eq.trans ?_ hg.map_eq
  apply Measure.map_congr
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae positive_bins] with p hp
  change fill past (binsOf (sample count p.1)) p.2 = fill past (observe p.1) p.2
  funext k
  by_cases hk : k ∈ past
  · rw [fill_inside hk,fill_inside hk]
  rw [fill_outside hk,fill_outside hk,hp k (le_of_not_gt hk)]

theorem PoissonFamily.histories_ae (h : PoissonFamily N P) {p : (ℝ → Slice) → Prop}
    (hp : ∀ᵐ ξ ∂process, p (fun t => history t ξ)) :
    ∀ᵐ ω ∂P, p (fun t => history t (reconstruct (sample N ω))) := by
  have he := timeline_law.comp
    (complete_law.comp (h.sample_law.prod (MeasurePreserving.id Response.Coordinates.law)))
  filter_upwards [Measure.ae_ae_of_ae_prod (he.quasiMeasurePreserving.ae hp)] with ω hω
  obtain ⟨y,hy⟩ := hω.exists
  have hx : (fun t => history t (reconstruct (sample N ω))) =
      fun t => history t (timeline (complete (sample N ω,y))) := by
    funext t
    exact timeline_eq (fun k hk => (fill_outside (S := past) (i := k) (not_lt_of_ge hk)
      (binsOf (sample N ω)) y).symm) t
  rw [hx]
  exact hy

def histories (ξ : Timeline) (t : ℝ) := history t ξ

@[fun_prop] theorem measurable_histories : Measurable histories :=
  Measurable.of_eval measurable_history

theorem PoissonFamily.histories_law (h : PoissonFamily N P) :
    MeasurePreserving (histories ∘ reconstruct ∘ sample N) P (process.map histories) := by
  have hm := measurable_histories.comp measurable_reconstruct
  refine ⟨hm.comp h.measurable_sample,?_⟩
  rw [← Function.comp_assoc,← Measure.map_map hm h.measurable_sample,h.sample_law.map_eq,
    Measure.map_map hm poisson_count.measurable_sample]
  exact Measure.map_congr (reconstruct_count.mono fun _ he => funext he)

private theorem fixed_count (h : PoissonFamily N P) (i : ℤ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, count i t (reconstruct (sample N ω)) = N i t ω := by
  let p (x : ClockPath.Sample) := count i t (reconstruct x) = x i t
  apply h.sample_law.quasiMeasurePreserving.ae (p := p)
  rw [ae_map_iff poisson_count.measurable_sample.aemeasurable (show MeasurableSet {x | p x} from
    measurableSet_eq_fun ((measurable_count i t).comp measurable_reconstruct)
      ((measurable_pi_apply _).comp (measurable_pi_apply _)))]
  filter_upwards [reconstruct_count] with ξ he
  simp [p,count,sample,he]

private theorem right_ext {f g : ℝ≥0 → ℕ}
    (hf : ∀ t, ∀ᶠ u in 𝓝[>] t, f u = f t)
    (hg : ∀ t, ∀ᶠ u in 𝓝[>] t, g u = g t)
    (he : ∀ q : ℚ, f (q:ℝ).toNNReal = g (q:ℝ).toNNReal) : f = g := by
  funext t
  obtain ⟨b,hb,hab⟩ := (nhdsGT_basis t).mem_iff.mp ((hf t).and (hg t))
  obtain ⟨q,hq,hb'⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hb)
  have hp : (q:ℝ).toNNReal ∈ Set.Ioo t b := by
    rw [Set.mem_Ioo,← NNReal.coe_lt_coe,← NNReal.coe_lt_coe,
      Real.coe_toNNReal _ (t.coe_nonneg.trans hq.le)]
    exact ⟨hq,hb'⟩
  obtain ⟨hx,hy⟩ := hab hp
  exact hx.symm.trans ((he q).trans hy)

theorem PoissonFamily.reconstructs (h : PoissonFamily N P) :
    ∀ᵐ ω ∂P, sample count (reconstruct (sample N ω)) = sample N ω := by
  have hr := h.histories_ae (p := fun w => ∀ i (t : ℝ≥0), ∀ᶠ u : ℝ≥0 in 𝓝[>] t,
    (w u {i}).length = (w t {i}).length) poisson_count.right
  filter_upwards [hr,h.right,ae_all_iff.mpr fun i => ae_all_iff.mpr fun q : ℚ =>
    fixed_count h i (q:ℝ).toNNReal] with ω hf hg he
  funext i
  exact right_ext (f := fun t => count i t (reconstruct (sample N ω)))
    (g := fun t => N i t ω) (hf i) (hg i) (he i)

end
end KPZ.ClockPath
