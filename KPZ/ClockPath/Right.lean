module

public import KPZ.ClockPath.Basic
import KPZ.Response.FineClocks

@[expose] public section

namespace KPZ.ClockPath

open MeasureTheory Filter Topology
open Intervals hiding step
open scoped Classical
noncomputable section

def Settles (t : ℝ) (ξ : Timeline) (B : Box) (w : History) : Prop :=
  ∃ q : ℚ, t < (q:ℝ) ∧ ∀ p : ℚ, t < (p:ℝ) ∧ p ≤ q → ξ (0,p) B = w

private theorem Settles.unique {t : ℝ} {ξ : Timeline} {B : Box} {w v : History}
    (hw : Settles t ξ B w) (hv : Settles t ξ B v) : w = v := by
  obtain ⟨p,hp,hw⟩ := hw
  obtain ⟨q,hq,hv⟩ := hv
  have h : t < (min p q : ℚ) := by rw [Rat.cast_min]; exact lt_min hp hq
  exact (hw _ ⟨h,min_le_left _ _⟩).symm.trans (hv _ ⟨h,min_le_right _ _⟩)

/-- The eventual finite-box histories at rational upper endpoints decreasing to `t`. -/
def history (t : ℝ) (ξ : Timeline) : Slice := fun B =>
  if h : ∃ w, 0 < t ∧ Settles t ξ B w then h.choose else []

theorem history_zero {t : ℝ} (ht : t ≤ 0) (ξ : Timeline) : history t ξ = empty := by
  funext B
  exact dite_eq_right fun ⟨_,h,_⟩ => ht.not_gt h

private theorem Settles.eq {t : ℝ} {ξ : Timeline} {B : Box} {w : History}
    (h : Settles t ξ B w) (ht : 0 < t) : history t ξ B = w := by
  have he : ∃ v, 0 < t ∧ Settles t ξ B v := ⟨w,ht,h⟩
  rw [history,dite_eq_left he]
  exact he.choose_spec.2.unique h

theorem measurable_uncurry_history : Measurable (Function.uncurry history) := by
  apply Measurable.of_eval
  intro B
  let E := fun w : History => {x : ℝ × Timeline | 0 < x.1 ∧ Settles x.1 x.2 B w}
  have hm (w) : MeasurableSet (E w) := by
    simp only [E,Settles,Set.ofPred_and,Set.ofPred_exists,Set.ofPred_forall]
    refine (measurableSet_lt measurable_const measurable_fst).inter
      (MeasurableSet.iUnion fun q => (measurableSet_lt measurable_fst measurable_const).inter
        (MeasurableSet.iInter fun p => MeasurableSet.imp ?_ ?_))
    · exact (measurableSet_lt measurable_fst measurable_const).inter (MeasurableSet.const _)
    · exact measurableSet_eq_fun ((measurable_pi_apply _).comp
        ((measurable_pi_apply _).comp measurable_snd)) measurable_const
  apply measurable_to_countable'
  intro w
  have he : {x : ℝ × Timeline | history x.1 x.2 B = w} =
      E w ∪ ((⋃ v, E v)ᶜ ∩ {x : ℝ × Timeline | [] = w}) := by
    ext x
    by_cases hx : ∃ v, x ∈ E v
    · obtain ⟨v,ht,hv⟩ := hx
      have h := hv.eq ht
      change history x.1 x.2 B = w ↔ x ∈ E w ∨ _
      constructor
      · intro hw
        rw [← hw,h]
        exact Or.inl ⟨ht,hv⟩
      · rintro (⟨_,hw⟩|hw)
        · exact hw.eq ht
        · exact (hw.1 (Set.mem_iUnion.mpr ⟨v,ht,hv⟩)).elim
    · have h : history x.1 x.2 B = [] := dite_eq_right hx
      simp [h,not_exists.mp hx]
  change MeasurableSet {x : ℝ × Timeline | history x.1 x.2 B = w}
  rw [he]
  exact (hm w).union ((MeasurableSet.iUnion hm).compl.inter (MeasurableSet.const _))

theorem measurable_history (t : ℝ) : Measurable (history t) :=
  measurable_uncurry_history.comp (measurable_const.prodMk measurable_id)

open Response.Coordinates in
private theorem settles_fixed {t : ℝ} (ht : 0 ≤ t) (B : Box) :
    ∀ᵐ ξ ∂process, Settles t ξ B (ξ (0,t) B) := by
  have h (n : ℕ) (p : ℚ) :
      ∀ᵐ ξ ∂process, ξ (t-step n,t+step n) B = [] → t < (p:ℝ) ∧ (p:ℝ) ≤ t+step n →
        ξ (0,p) B = ξ (0,t) B := by
    by_cases htp : t < (p:ℝ) ∧ (p:ℝ) ≤ t+step n
    · filter_upwards [concat ht htp.1.le, subinterval (sub_le_self t (step_pos n).le)
        htp.1.le htp.2 B] with ξ hc hs he _
      simp only [hc,join,hs he,List.append_nil]
    · exact ae_of_all _ fun _ _ h => (htp h).elim
  filter_upwards [quiet t B, ae_all_iff.mpr fun n => ae_all_iff.mpr (h n)] with ξ hq hξ
  obtain ⟨n,hn⟩ := hq.exists
  obtain ⟨q,htq,hq⟩ := exists_rat_btwn (lt_add_of_pos_right t (step_pos n))
  exact ⟨q,htq,fun p hp => hξ n p hn ⟨hp.1,(Rat.cast_le.mpr hp.2).trans hq.le⟩⟩

theorem exact_history (t : ℝ) : ∀ᵐ ξ ∂process, history t ξ = ξ (0,t) := by
  rcases le_or_gt t 0 with ht|ht
  · filter_upwards [inactive ht] with ξ h
    rw [history_zero ht,h]
  filter_upwards [ae_all_iff.mpr (settles_fixed ht.le)] with ξ h
  exact funext fun B => (h B).eq ht

private def Coherent (ξ : Timeline) : Prop :=
  ∀ p q : ℚ, 0 < (p:ℝ) → p ≤ q → ∀ B, (ξ (0,p) B).IsPrefix (ξ (0,q) B)

private theorem coherent_ae : ∀ᵐ ξ ∂process, Coherent ξ := by
  refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun q =>
    ae_all_iff.mpr fun hp => ae_all_iff.mpr fun hpq => ?_
  filter_upwards [concat hp.le (Rat.cast_le.mpr hpq)] with ξ hc B
  rw [hc,join]
  exact ⟨_,rfl⟩

private theorem Coherent.settles {ξ : Timeline} (h : Coherent ξ) {t : ℝ} (ht : 0 < t)
    (B : Box) : Settles t ξ B (history t ξ B) := by
  let S : Set ℕ := {n | ∃ q : ℚ, t < (q:ℝ) ∧ (ξ (0,q) B).length = n}
  obtain ⟨q,hq⟩ := exists_rat_gt t
  have hs : S.Nonempty := ⟨_,q,hq,rfl⟩
  obtain ⟨p,hp,he⟩ := Nat.sInf_mem hs
  have hw : Settles t ξ B (ξ (0,p) B) := by
    refine ⟨p,hp,fun u hu => (h _ _ (ht.trans hu.1) hu.2 B).eq_of_length_le ?_⟩
    rw [he]
    exact Nat.sInf_le ⟨u,hu.1,rfl⟩
  rw [hw.eq ht]
  exact hw

theorem settles_history :
    ∀ᵐ ξ ∂process, ∀ t : ℝ, 0 ≤ t → ∀ B, Settles t ξ B (history t ξ B) := by
  filter_upwards [coherent_ae,exact_history 0,ae_all_iff.mpr (settles_fixed le_rfl)]
    with ξ h h₀ he t ht B
  rcases ht.eq_or_lt with rfl|ht
  · rw [h₀]
    exact he B
  exact h.settles ht B

theorem regular_history : ∀ᵐ ξ ∂process, Regular (fun t => history t ξ) := by
  have hc (p : ℚ) : ∀ᵐ ξ ∂process, Consistent (ξ (0,p)) :=
    (clock_law 0 p).quasiMeasurePreserving.ae (clocks_consistent _)
  filter_upwards [ae_all_iff.mpr hc,coherent_ae,settles_history] with ξ hc hm hs
  refine ⟨fun _ ht => history_zero ht ξ,?_,?_,?_⟩
  · intro t A B hAB
    rcases le_or_gt t 0 with ht|ht
    · rw [history_zero ht]
      rfl
    obtain ⟨p,hp,hA⟩ := hs t ht.le A
    obtain ⟨q,hq,hB⟩ := hs t ht.le B
    have h : t < (min p q : ℚ) := by rw [Rat.cast_min]; exact lt_min hp hq
    rw [← hA _ ⟨h,min_le_left _ _⟩, ← hB _ ⟨h,min_le_right _ _⟩]
    exact hc _ _ _ hAB
  · intro s t hst B
    rcases le_or_gt s 0 with h|h
    · rw [history_zero h]
      exact List.nil_prefix
    obtain ⟨p,hp,hp'⟩ := hs s h.le B
    obtain ⟨q,hq,hq'⟩ := hs t (h.le.trans hst) B
    have h' : s < (min p q : ℚ) := by rw [Rat.cast_min]; exact lt_min hp (hst.trans_lt hq)
    rw [← hp' _ ⟨h',min_le_left _ _⟩,← hq' q ⟨hq,le_rfl⟩]
    exact hm _ _ (h.trans h') (min_le_right _ _) _
  · intro t B
    rcases lt_or_ge t 0 with ht|ht
    · filter_upwards [Ioo_mem_nhdsGT ht] with u hu
      rw [history_zero hu.2.le,history_zero ht.le]
    obtain ⟨q,hq,h⟩ := hs t ht B
    filter_upwards [Ioo_mem_nhdsGT hq] with u hu
    apply Settles.eq _ (ht.trans_lt hu.1)
    exact ⟨q,hu.2,fun p hp => h p ⟨hu.1.trans hp.1,hp.2⟩⟩

end
end KPZ.ClockPath
