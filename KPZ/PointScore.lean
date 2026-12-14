module

public import KPZ.ScoreError

@[expose] public section

namespace KPZ

open MeasureTheory Real
open scoped NNReal ENNReal
noncomputable section

def ExactScore (i j : ℤ) (ω : Slice) (k : ℕ) :=
  (fromSite i (j-i) k).arrived ω ∧ ¬(fromSite i (j-i) (k+1)).arrived ω

open Classical in
def passageScore (i j : ℤ) (ω : Slice) : WithBot ℕ :=
  if h : ∃ k, ExactScore i j ω k then ↑h.choose else ⊥

variable {i j : ℤ} {ω : Slice} {k l : ℕ}

theorem fromSite_mono (h : k ≤ l) (hl : (fromSite i j l).arrived ω) :
    (fromSite i j k).arrived ω := by
  obtain ⟨B,w,p,e,s⟩ := hl
  exact ⟨B,w,p,e,h.trans s⟩

theorem ExactScore.le (h : ExactScore i j ω k) (hl : (fromSite i (j-i) l).arrived ω) :
    l ≤ k := le_of_not_gt (fun e => h.2 (fromSite_mono e hl))

theorem ExactScore.unique (h : ExactScore i j ω k) (h' : ExactScore i j ω l) : k = l :=
  le_antisymm (h'.le h.1) (h.le h'.1)

theorem passageScore_eq : passageScore i j ω = ↑k ↔ ExactScore i j ω k := by
  unfold passageScore
  split
  next h =>
    exact (WithBot.coe_eq_coe (a := h.choose) (b := k)).trans
      ⟨fun e => e ▸ h.choose_spec,fun he => h.choose_spec.unique he⟩
  next h => exact iff_of_false (Ne.symm WithBot.coe_ne_bot) (fun he => h ⟨k,he⟩)

theorem passageScore_measurable (i j : ℤ) (k : ℕ) :
    MeasurableSet {ω | passageScore i j ω = ↑k} := by
  simp_rw [passageScore_eq]
  exact (fromSite i (j-i) k).measurable_arrived.inter
    (fromSite i (j-i) (k+1)).measurable_arrived.compl

theorem score_at_origin :
    (fromSite 0 (j-0) k).arrived ω ↔ (point j k).arrived ω := by
  rw [sub_zero]
  rfl

theorem point_score_eq :
    passageScore 0 j ω = ↑k ↔ (point j k).arrived ω ∧ ¬(point j (k+1)).arrived ω := by
  rw [passageScore_eq,ExactScore,score_at_origin,score_at_origin]

theorem ExactScore.le_seed (h : ExactScore i j ω k) (hd : FiniteDepth ω i) :
    k ≤ seed i ω := by
  obtain ⟨B,w,p,_,s⟩ := h.1
  exact s.trans (p.le_best.trans (hd.le_seed B))

theorem fromSite_score (hd : FiniteDepth ω i) :
    (fromSite i (j-i) k).arrived ω ↔ (k : WithBot ℕ) ≤ passageScore i j ω := by
  constructor
  · intro h
    let S := {l | (fromSite i (j-i) l).arrived ω}
    have hb : BddAbove S := by
      refine ⟨seed i ω,?_⟩
      rintro l ⟨B,w,p,e,s⟩
      exact s.trans (p.le_best.trans (hd.le_seed B))
    have hm : ExactScore i j ω (sSup S) :=
      ⟨Nat.sSup_mem ⟨k,h⟩ hb,fun e => (Nat.not_succ_le_self _) (le_csSup hb e)⟩
    rw [passageScore_eq.mpr hm]
    exact WithBot.coe_le_coe.mpr (le_csSup hb h)
  · unfold passageScore
    split
    next h =>
      exact fun he => fromSite_mono (WithBot.coe_le_coe.mp he) h.choose_spec.1
    next => exact fun he => (WithBot.not_coe_le_bot k he).elim

theorem point_score (hd : FiniteDepth ω 0) :
    (point j k).arrived ω ↔ (k : WithBot ℕ) ≤ passageScore 0 j ω := by
  rw [← score_at_origin,fromSite_score hd]

theorem score_has_path (h : passageScore i j ω = ↑k) :
    ∃ B w, Path (ω B) i w ∧ endpoint i w = j ∧ score w = k := by
  have hs := passageScore_eq.mp h
  obtain ⟨B,w,p,e,s⟩ := hs.1
  refine ⟨B,w,p,by rw [endpoint_disp,e]; ring,le_antisymm ?_ s⟩
  exact hs.le ⟨B,w,p,e,le_rfl⟩

end
end KPZ
