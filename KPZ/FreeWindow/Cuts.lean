module

public import KPZ.FreeWindow.Shift

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

open Response HeightMoments

variable {P : ℝ → List Move} {l : List Move} {z H : ℝ}

variable {T : ℝ}

def ends (b c R T : ℝ) :=
  insert T (range ((↑) : ℚ → ℝ) ∪
    range (fun j : ℤ => ((j:ℝ)-c-R)/b) ∪ range (fun j : ℤ => ((j:ℝ)-c+R)/b))

theorem ends_countable (b c R T : ℝ) : (ends b c R T).Countable :=
  (((countable_range _).union (countable_range _)).union (countable_range _)).insert _

theorem stretch (hd : d ≤ T) (ho : d ∉ ends b c R T) (hx : |(i:ℝ)-(c+b*d)| ≤ R) :
    ∀ᶠ v in 𝓝[>] d, v < T ∧ |(i:ℝ)-(c+b*v)| ≤ R := by
  have h : d < T := hd.lt_of_ne (fun e => ho (e ▸ mem_insert _ _))
  by_cases hb : b = 0
  · filter_upwards [Ioo_mem_nhdsGT h] with v hv
    exact ⟨hv.2,by simpa [hb] using hx⟩
  have hx' : |(i:ℝ)-(c+b*d)| < R := by
    refine hx.lt_of_ne fun he => ho (mem_insert_of_mem _ ?_)
    rcases le_total 0 ((i:ℝ)-(c+b*d)) with he'|he'
    · rw [abs_of_nonneg he'] at he
      exact .inl (.inr ⟨i,(div_eq_iff hb).mpr (by linarith)⟩)
    rw [abs_of_nonpos he'] at he
    exact .inr ⟨i,(div_eq_iff hb).mpr (by linarith)⟩
  have h' := (show Continuous (fun v : ℝ => |(i:ℝ)-(c+b*v)|) by fun_prop)
    |>.continuousAt (x := d) |>.continuousWithinAt (s := Ioi d) |>.eventually (gt_mem_nhds hx')
  filter_upwards [h',Ioo_mem_nhdsGT h] with v hv hv'
  exact ⟨hv'.2,hv.le⟩

theorem start_cut (hw : Regular w) (had : a < d)
    (hp : Follows w b c R a d i l) (hf : loss b m i l (d-a) < -z) :
    ∃ q : ℚ, a < (q:ℝ) ∧ (q:ℝ) < d ∧ Follows w b c R q d i l ∧ loss b m i l (d-q) < -z := by
  have hc : Continuous (fun t => loss b m i l (d-t)) := by unfold loss; fun_prop
  have he : ∀ᶠ t in 𝓝[>] a, loss b m i l (d-t) < -z :=
    hc.continuousAt.continuousWithinAt.eventually (gt_mem_nhds hf)
  obtain ⟨v,hv,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hw.right a {i}).and (he.and (Ioo_mem_nhdsGT had)))
  obtain ⟨q,ha,hq⟩ := exists_rat_btwn (show a < v from hv)
  obtain ⟨hh,ht,_,hd⟩ := hs (show (q:ℝ) ∈ Ioo a v from ⟨ha,hq⟩)
  exact ⟨q,ha,hd,hp.trim hw ha.le hd.le hh,ht⟩

theorem end_cut (hw : Regular w) (had : a ≤ d) (hd : d ≤ T)
    (hp : Follows w b c R a d i l) (hf : loss b m i l (d-a) < -z) :
    ∃ v ∈ ends b c R T, d ≤ v ∧ v ≤ T ∧ Follows w b c R a v i l ∧ loss b m i l (v-a) < -z := by
  by_cases ho : d ∈ ends b c R T
  · exact ⟨d,ho,le_rfl,hd,hp,hf⟩
  have hc : Continuous (fun t => loss b m i l (t-a)) := by unfold loss; fun_prop
  have he : ∀ᶠ t in 𝓝[>] d, loss b m i l (t-a) < -z :=
    hc.continuousAt.continuousWithinAt.eventually (gt_mem_nhds hf)
  have hx : |(endpoint i l:ℝ)-(c+b*d)| ≤ R := by
    obtain ⟨P,_,hs,rfl⟩ := hp
    simpa [site] using hs d ⟨had,le_rfl⟩
  obtain ⟨v,hv,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hw.right d {endpoint i l}).and (he.and (stretch hd ho hx)))
  obtain ⟨q,hq,hqv⟩ := exists_rat_btwn (show d < v from hv)
  obtain ⟨hh,ht,h₁,_⟩ := hs (show (q:ℝ) ∈ Ioo d v from ⟨hq,hqv⟩)
  refine ⟨q,mem_insert_of_mem _ (.inl (.inl ⟨q,rfl⟩)),hq.le,h₁.le,
    hp.extend hw had hq.le hh ?_,ht⟩
  rintro u ⟨hu,hu'⟩
  rcases hu.eq_or_lt with rfl|hu
  · exact hx
  exact (hs (show u ∈ Ioo d v from ⟨hu,hu'.trans_lt hqv⟩)).2.2.2

theorem breach_iff (hw : Regular w) (hz : 0 ≤ z) :
    Breach w b c R m z T ↔ ∃ q : ℚ, ∃ v ∈ ends b c R T,
      0 ≤ (q:ℝ) ∧ (q:ℝ) ≤ v ∧ v ≤ T ∧
      observed w b c R q v (fun i l => loss b m i l (v-q) < -z) := by
  constructor
  · rintro ⟨a,d,ha,had,hd,i,P,hp,hx,hf⟩
    have h : a < d := by
      refine had.lt_of_ne ?_
      rintro rfl
      simp [loss,hp.start,score,endpoint] at hf
      linarith
    have ht : Follows w b c R a d i (P d) := ⟨P,hp,hx,rfl⟩
    obtain ⟨q,hq,hq',hs,he⟩ := start_cut hw h ht hf
    obtain ⟨v,hv,hdv,hv',⟨Q,hw',hy,hQ⟩,hh⟩ := end_cut hw hq'.le hd hs he
    exact ⟨q,v,hv,ha.trans hq.le,hq'.le.trans hdv,hv',
      (observed_iff hw (hq'.le.trans hdv)).mpr ⟨i,Q,hw',hy,by simpa only [hQ] using hh⟩⟩
  rintro ⟨q,v,_,ha,hq,hd,h⟩
  exact ⟨q,v,ha,hq,hd,(observed_iff hw hq).mp h⟩

theorem measurable_breach (b c R m T : ℝ) (hz : 0 ≤ z) :
    NullMeasurableSet {ξ | Breach (clocksAt ξ) b c R m z T} process := by
  have hm : MeasurableSet (⋃ q : ℚ, ⋃ v ∈ ends b c R T, {ξ |
      0 ≤ (q:ℝ) ∧ (q:ℝ) ≤ v ∧ v ≤ T ∧
      observed (clocksAt ξ) b c R q v (fun i l => loss b m i l (v-q) < -z)}) := by
    simp only [Set.ofPred_and]
    exact MeasurableSet.iUnion fun q => MeasurableSet.biUnion (ends_countable _ _ _ _) fun v _ =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter (measurable_observed _ _ _ _ _ _)))
  refine hm.nullMeasurableSet.congr (eventuallyEqSet_iff.mpr ?_)
  filter_upwards [regular_history] with ξ hw
  simp only [Set.mem_iUnion,Set.mem_ofPred_eq,exists_prop]
  exact (breach_iff hw hz).symm

theorem measurable_bad (b H R : ℝ) (hz : 0 ≤ z) :
    NullMeasurableSet {ξ | Bad b H R z ξ} process := by
  simp only [bad_iff,Set.ofPred_or]
  have hs := (timeShift_law (-H)).quasiMeasurePreserving
  exact ((measurable_breach _ _ _ _ _ hz).preimage hs).union
    ((measurable_breach _ _ _ _ _ hz).preimage hs)

end
end KPZ.FreeWindow
