module

public import KPZ.Arrival
public import KPZ.Response.Contact
public import KPZ.Response.Eligible

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Meeting

variable {t a N : ℝ≥0} {s r : ℝ} {A : ℝ}

private def recent (w : ℤ) := ⋃ i ∈ window w 1, rings i

private theorem quiet_cut (ht : t < N) (w : ℤ) :
    ∀ᵐ ξ ∂process, ∃ q : ℚ, (t:ℝ) < q ∧ (q:ℝ) < N ∧ ξ (q,N) ∉ recent w := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_lt_add fun ε he => ?_) measureReal_nonneg
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt (show (t:ℝ) < N from ht)
    (show (N:ℝ)-ε/3 < N by linarith))
  have hm : MeasurableSet (recent w) :=
    MeasurableSet.biUnion (window w 1).countable_toSet fun i _ => measurable_rings _
  have hb : (clocks (Intervals.duration q N)).real (recent w) ≤ 3*((N:ℝ)-q) := by
    apply le_trans (measureReal_biUnion_finset_le (window w 1) rings)
    apply le_trans (Finset.sum_le_sum fun i _ => ring_prob (Intervals.duration q N) i)
    simp [Intervals.duration,Real.coe_toNNReal _ (sub_nonneg.mpr hq'.le),window_card]
    linarith
  rw [← (clock_law q N).measureReal_preimage hm.nullMeasurableSet] at hb
  apply lt_of_le_of_lt _ (hb.trans_lt (by linarith only [(max_lt_iff.mp hq).2]))
  refine measureReal_mono ?_
  intro ξ hξ
  by_contra hn
  exact hξ ⟨q,(max_lt_iff.mp hq).1,hq',hn⟩

theorem split_terminal (hs : s ≤ r) (hr : r ≤ N) :
    ∀ᵐ ξ ∂process, ∀ x w, FreeEnd x w (ξ (s,N)) → ∃ y, OptimalThrough s r N x y w ξ := by
  filter_upwards [concat hs hr,cut_depth s r,cut_depth r N,cut_consistent s r,
    cut_consistent r N,cut_depth s N] with ξ he h₁ h₂ h₃ h₄ h₅ x w hw
  unfold FreeEnd at hw
  rw [he] at hw h₅
  obtain ⟨y,k,l,hk,hl,h⟩ := passage_split h₁ h₂ h₃ h₄ (h₅ x) hw
  rw [← he] at h
  exact ⟨y,k,l,hk,hl,h.le⟩

private theorem quiet_terminal (hs : s ≤ r) (hr : r ≤ N) :
    ∀ᵐ ξ ∂process, ∀ x w, FreeEnd x w (ξ (s,N)) → ξ (r,N) ∉ recent w →
      OptimalThrough s r N x w w ξ := by
  filter_upwards [split_terminal hs hr,cut_consistent r N] with ξ hh hc x w hw hn
  obtain ⟨y,hy⟩ := hh x w hw
  suffices y = w by subst y; exact hy
  obtain ⟨_,_,_,hl,_⟩ := hy
  obtain ⟨B,u,p,he,_⟩ := score_has_path hl
  by_cases h : u = []
  · subst u
    exact he
  obtain ⟨i,hi,hm⟩ := p.last_ring h
  rw [he] at hi
  exact (hn (Set.mem_iUnion₂.mpr ⟨i,hi,rings_of_mem hc hm⟩)).elim

theorem same_terminal (ht : t < N) :
    ∀ᵐ ξ ∂process, ∀ y w, FreeEnd 0 w (ξ (0,N)) → FreeEnd y w (ξ (t,N)) →
      Contact t N y w w ξ := by
  have hh (s : ℝ) : ∀ᵐ ξ ∂process, ∀ q : ℚ, s ≤ q → (q:ℝ) ≤ N →
      ∀ x w, FreeEnd x w (ξ (s,N)) → ξ (q,N) ∉ recent w → OptimalThrough s q N x w w ξ :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun hs =>
      ae_all_iff.mpr fun hq => quiet_terminal hs hq
  filter_upwards [ae_all_iff.mpr (quiet_cut ht),hh 0,hh t] with ξ h h₁ h₂ y w hw hv
  obtain ⟨q,hq,hq',hn⟩ := h w
  exact ⟨q,hq,hq',w,h₁ q (t.coe_nonneg.trans hq.le) hq'.le _ _ hw hn,
    h₂ q hq.le hq'.le _ _ hv hn⟩

theorem forward (ht : t ≤ a) (ha : a ≤ N) :
    ∀ᵐ ξ ∂process, ∀ x w, Eligible t N A x ξ → LastEnd x w (ξ (t,N)) →
      ∃ y, Eligible a N A y ξ ∧ LastEnd y w (ξ (a,N)) := by
  have ht' : (t:ℝ) ≤ a := ht
  have ha' : (a:ℝ) ≤ N := ha
  filter_upwards [split_terminal ht' ha',lastEnd_suffix ht' ha',
    cut_join t.coe_nonneg ht',cut_depth a N] with ξ h h₁ h₂ h₃ x w hx hw
  obtain ⟨y,hy⟩ := h x w hw.1
  refine ⟨y,?_,h₁ _ _ _ hw hy⟩
  obtain ⟨k,hk,hs⟩ := hx
  obtain ⟨l,m,hl,hm,he⟩ := hy
  obtain ⟨n,hn,hn'⟩ := h₂ 0 x y _ _ hk hl
  have hm' := (passageScore_eq.mp hm).le_seed (h₃ _)
  have hu : k + seed x (ξ (t,N)) ≤ n + seed y (ξ (a,N)) := by omega
  exact ⟨n,hn,hs.trans (add_le_add_left (by exact_mod_cast hu) A)⟩

def Branches (a N : ℝ≥0) (A : ℝ) (ξ : Timeline) : Prop :=
  ∃ x y w v : ℤ, Eligible a N A x ξ ∧ Eligible a N A y ξ ∧
    LastEnd x w (ξ (a,N)) ∧ LastEnd y v (ξ (a,N)) ∧ w ≠ v

theorem branches (ht : t ≤ a) (ha : a < N) (hA : 0 ≤ A) :
    ∀ᵐ ξ ∂process, ¬NearMeeting t N A ξ → Branches a N A ξ := by
  have ha' : (a:ℝ) ≤ N := ha.le
  filter_upwards [same_terminal (ht.trans_lt ha),forward (A := A) ht ha.le,
      split_terminal a.coe_nonneg ha',lastEnd_suffix a.coe_nonneg ha',cut_depth a N]
    with ξ hh hp hs hl hd hn
  unfold NearMeeting at hn
  push Not at hn
  obtain ⟨w,x,v,hw,hv,k,hk,hx,hne⟩ := hn
  obtain ⟨y,hy,hvy⟩ := hp x v ⟨k,hk,hx⟩ hv
  obtain ⟨z,hz⟩ := hs _ _ hw.1
  refine ⟨z,y,w,v,?_,hy,hl _ _ _ hw hz,hvy,fun e => ?_⟩
  · obtain ⟨l,m,hl',hm,he⟩ := hz
    have hm' := (passageScore_eq.mp hm).le_seed (hd _)
    exact ⟨l,hl',(show (seed 0 (ξ (0,N)):ℝ) ≤ l + (seed z (ξ (a,N)):ℝ) by
      exact_mod_cast he.trans (Nat.add_le_add_left hm' l)).trans (le_add_of_nonneg_right hA)⟩
  · subst v
    exact hne (hh _ _ hw.1 hv.1)

end Meeting

end Response

end
end KPZ
