module

public import KPZ.Response.InteriorCuts

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Meeting

variable {a N t : ℝ≥0} {A E c u L : ℝ} {x : ℤ} {ω : Slice}

def reach (N : ℝ≥0) : Box := window 0 ⌊10*(N:ℝ)⌋₊

theorem reach_card (hn : 1 ≤ N) : ((reach N).card:ℝ) ≤ 21*N := by
  rw [reach,window_card]
  push_cast
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  linarith only [Nat.floor_le (by positivity : 0 ≤ 10*(N:ℝ)),hn']

def Scores (a N : ℝ≥0) (A E : ℝ) (ξ : Timeline) : Prop :=
  ∀ x, Eligible a N A x ξ →
    x ∈ reach N ∧ |(seed x (ξ (a,N)):ℝ) - speed*((N:ℝ)-a)| ≤ E

private theorem short (hN : a ≤ N) :
    process.real {ξ | ∃ B w, Path (ξ (0,a) B) 0 w ∧ 10*(N:ℝ) < w.length} ≤ exp (-(N:ℝ)) := by
  let P := {ω : Slice | ∃ B w, Path (ω B) 0 w ∧ 10*(N:ℝ) < w.length}
  have hm : MeasurableSet P := by
    unfold P
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun B => ?_
    exact (Set.to_countable {r : History | ∃ w, Path r 0 w ∧ 10*(N:ℝ) < w.length}).measurableSet.preimage
      (show Measurable (fun ω : Slice => ω B) from measurable_pi_apply B)
  change process.real ((fun ξ : Timeline => ξ (0,a)) ⁻¹' P) ≤ _
  rw [(cut_law (sub_zero (a:ℝ))).measureReal_preimage hm.nullMeasurableSet]
  apply (path_length_tail _ _ _).trans
  rw [exp_le_exp]
  linarith only [NNReal.coe_le_coe.mpr hN]

private theorem site (ht : 0 < t) (hN : t ≤ N) (hc : 0 < c) (hu : 0 < u)
    (hd : FiniteDepth ω x) (h : GoodSite t c u x ω) :
    |(seed x ω:ℝ)-speed*t| ≤ u*beta N := by
  have he := mul_le_mul_of_nonneg_left (beta_mono ht hN) hu.le
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨y,hy⟩ := freeEnd_exists hd
    have hb := h.1 y _ hy
    have hp := mul_nonneg (costSlope_pos ht hc).le (abs_nonneg ((y:ℝ)-x))
    linarith only [hb,hp,he]
  · rcases h.2 with hs|⟨k,hk,hk'⟩
    · linarith only [hs,he,Nat.cast_nonneg (α := ℝ) (seed x ω)]
    · have hh := Nat.cast_le (α := ℝ) |>.mpr ((passageScore_eq.mp hk).le_seed hd)
      linarith only [hk',hh,he]

theorem scores_tail (hk : KernelEstimates) (m : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ N : ℝ≥0 in atTop, ∀ a : ℝ≥0, (a:ℝ) ≤ 2*N/3 →
      ∀ A u : ℝ, 0 < u → process.real {ξ | ¬Scores a N A (u*beta N) ξ} ≤
        exp (-(N:ℝ)) + L*N/u^m := by
  obtain ⟨c,hc,_,h⟩ := site_cost_tails hk
  obtain ⟨C,hC,h'⟩ := h m
  obtain ⟨T,hT⟩ := eventually_atTop.mp h'
  refine ⟨21*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (3*T)] with N hN hNT a ha A u hu
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have ha' : a < N := NNReal.coe_lt_coe.mp (by linarith)
  let t := N-a
  have he : (N:ℝ)-a = t := (NNReal.coe_sub ha'.le).symm
  have ht : 0 < t := tsub_pos_of_lt ha'
  have hT' : T ≤ t := NNReal.coe_le_coe.mp (by
    have h' := NNReal.coe_le_coe.mpr hNT
    push_cast at h'
    linarith only [ha,he,h'])
  let bad := fun x : ℤ => {ξ : Timeline | ¬GoodSite t c u x (ξ (a,N))}
  have hh (x : ℤ) : process.real (bad x) ≤ C/u^m := by
    change process.real ((fun ξ : Timeline => ξ (a,N)) ⁻¹' {ω | ¬GoodSite t c u x ω}) ≤ _
    rw [(cut_law he).measureReal_preimage (s := {ω | ¬GoodSite t c u x ω})
      (goodSite_measurable t c u x).compl.nullMeasurableSet]
    refine le_trans (measureReal_mono ?_) (hT _ hT' u hu (x/cellSize t))
    exact fun _ hn h => hn (h x (mem_cell (cellSize_pos ht) x))
  have hj : process.real (⋃ x ∈ reach N, bad x) ≤ 21*C*N/u^m := by
    apply (measureReal_biUnion_finset_le _ _).trans
    apply (Finset.sum_le_sum (fun i _ => hh i)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (reach_card hN) (by positivity : 0 ≤ C/u^m)).trans
    exact le_of_eq (by ring)
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add (short ha'.le) hj))
  apply ENNReal.toReal_mono (measure_ne_top process _)
  apply measure_mono_ae
  filter_upwards [cut_depth a N] with ξ hd hn
  by_contra hx
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_exists,Set.mem_iUnion,bad,
    not_and,not_not] at hx
  apply hn
  rintro x ⟨k,hk,_⟩
  obtain ⟨B,w,hp,hx',_⟩ := score_has_path hk
  have hm : x ∈ reach N := by
    rw [reach,mem_window,← hx']
    exact (Nat.le_add_right _ _).trans ((decision_bound _ _).trans
      (Nat.le_floor (not_lt.mp (hx.1 B w hp))))
  rw [he]
  exact ⟨hm,site ht tsub_le_self hc hu (hd x) (hx.2 x hm)⟩

end Meeting

end Response

end
end KPZ
