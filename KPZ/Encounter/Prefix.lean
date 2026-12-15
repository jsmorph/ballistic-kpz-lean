module

public import KPZ.Response.Prizes

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response

private def Reached (v : History) (x : ℤ) := ∃ w, Path v 0 w ∧ endpoint 0 w = x

private theorem base_word (J : Prizes) (I : Finset ℤ) :
    ∃ v : History, ∀ i ∈ I, Reached v (J.site i) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert i I _ ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨r,⟨w,hw,hw',_⟩,_⟩ := point_word (J.site i) 0
    refine ⟨r++v,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · obtain ⟨p,hp,hp',_⟩ := hw.insert (List.sublist_append_left r v)
      exact ⟨p,hp,hp'.trans hw'⟩
    · obtain ⟨q,hq,hq'⟩ := hv j hj
      obtain ⟨p,hp,hp',_⟩ := hq.insert (List.sublist_append_right r v)
      exact ⟨p,hp,hp'.trans hq'⟩

private theorem attained {v : History} {x : ℤ} (h : Reached v x) :
    ∃ p, Path v 0 p ∧ endpoint 0 p = x ∧
      ∀ w, Path v 0 w → endpoint 0 w = x → score w ≤ score p := by
  classical
  let S := (Finset.range (v.length+1)).filter (fun k =>
    ∃ p, Path v 0 p ∧ endpoint 0 p = x ∧ score p = k)
  have hm : ∀ w, Path v 0 w → endpoint 0 w = x → score w ∈ S := by
    intro w hw hw'
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,w,hw,hw',rfl⟩
    have := decision_bound 0 w
    have := hw.length_le
    omega
  obtain ⟨q,hq,hq'⟩ := h
  obtain ⟨k,hk,hmax⟩ := S.exists_max_image id ⟨_,hm q hq hq'⟩
  obtain ⟨p,hp,hp',rfl⟩ := (Finset.mem_filter.mp hk).2
  exact ⟨p,hp,hp',fun w hw h => hmax _ (hm w hw h)⟩

private theorem staying (x : ℤ) (m : ℕ) :
    ∃ w, Path (List.replicate m x) x w ∧ endpoint x w = x ∧ score w = m := by
  induction m with
  | zero => exact ⟨[],.nil _,rfl,rfl⟩
  | succ m ih =>
    obtain ⟨w,hw,hx,he⟩ := ih
    rw [List.replicate_succ]
    exact ⟨.stay::w,.act .stay hw,hx,by simp [score,Move.reward,he,Nat.add_comm]⟩

private theorem repeat_path (z : ℤ) (m : ℕ) {x : ℤ} {w : List Move}
    (h : Path (List.replicate m z) x w) :
    w = [] ∨ (x = z ∧ z-1 ≤ endpoint x w ∧ endpoint x w ≤ z+1) := by
  induction m generalizing x w with
  | zero => simp at h; cases h; exact .inl rfl
  | succ m ih =>
    rw [List.replicate_succ] at h
    cases h with
    | skip hn h => exact .inl ((ih h).resolve_right (fun hh => hn hh.1.symm))
    | act a h =>
      refine Or.inr ⟨rfl,?_⟩
      rw [endpoint]
      rcases ih h with rfl|h'
      · cases a <;> simp [endpoint,Move.dest] <;> omega
      · exact h'.2


structure Encodes (J : Prizes) (I : Finset ℤ) (P : ℕ) (C : ℝ) (v : History) : Prop where
  lower : ∀ i ∈ I, ∃ w, Path v 0 w ∧ endpoint 0 w = J.site i ∧
    J.reward i + C - 1 ≤ (score w:ℝ)
  upper : ∀ w, Path v 0 w →
    (score w ≤ P ∧ (endpoint 0 w).natAbs ≤ P) ∨
      ∃ i ∈ I, J.site i - 1 ≤ endpoint 0 w ∧ endpoint 0 w ≤ J.site i + 1 ∧
        (score w:ℝ) ≤ J.reward i + C

private theorem build_word (J : Prizes) {r : History} (hr : ∀ i ∈ J.indices, Reached r (J.site i))
    {C : ℝ} (hC : ∀ i ∈ J.indices, r.length ≤ J.reward i + C)
    (I : Finset ℤ) (hI : I ⊆ J.indices) :
    ∃ v : History, r.Sublist v ∧ Encodes J I r.length C v := by
  induction I using Finset.induction_on_max_value J.reward with
  | empty =>
    refine ⟨r,List.Sublist.refl _,by simp,?_⟩
    intro w hw
    have := decision_bound 0 w
    have := hw.length_le
    exact .inl (by omega)
  | insert i I _ hmax ih =>
    have hi := hI (Finset.mem_insert_self i I)
    obtain ⟨v,hrv,hv⟩ := ih ((Finset.subset_insert _ _).trans hI)
    obtain ⟨p,hp,hp'⟩ := hr i hi
    obtain ⟨q,hq,hq',_⟩ := hp.insert hrv
    obtain ⟨u,hu,hu',hu''⟩ := attained (v := v) (x := J.site i) ⟨q,hq,hq'.trans hp'⟩
    have h₁ : (score u:ℝ) ≤ J.reward i + C := by
      rcases hv.upper _ hu with h|⟨j,hj,_,_,h⟩
      · exact (Nat.cast_le.mpr h.1).trans (hC i hi)
      · exact h.trans (add_le_add_left (hmax _ hj) _)
    let m := ⌊J.reward i + C⌋₊ - score u
    have hm : score u + m = ⌊J.reward i + C⌋₊ :=
      Nat.add_sub_of_le (Nat.le_floor h₁)
    let s := List.replicate m (J.site i)
    have hs := List.sublist_append_left v s
    refine ⟨v++s,hrv.trans hs,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · obtain ⟨w,hw,hw',he⟩ := staying (J.site j) m
        refine ⟨u++w,hu.append (by rw [hu']; exact hw),by rw [endpoint_append,hu',hw'],?_⟩
        rw [score_append,he,hm]
        linarith only [Nat.lt_floor_add_one (J.reward j + C)]
      · obtain ⟨w,hw,hw',he⟩ := hv.lower j hj
        obtain ⟨w',hw₁,hw₂,hw₃,_⟩ := hw.insert hs
        exact ⟨w',hw₁,hw₂.trans hw',he.trans (Nat.cast_le.mpr hw₃)⟩
    · intro w hw
      obtain ⟨p,b,rfl,hp,hb⟩ := hw.split
      rw [endpoint_append,score_append]
      rcases repeat_path _ _ hb with rfl|⟨he,hf,hg⟩
      · rw [endpoint,score,add_zero]
        exact (hv.upper _ hp).imp_right fun ⟨j,hj,hh⟩ => ⟨j,Finset.mem_insert_of_mem hj,hh⟩
      · refine Or.inr ⟨i,Finset.mem_insert_self _ _,hf,hg,?_⟩
        have hl : score b ≤ m := by
          have hb' : b.length ≤ m := by simpa [s] using hb.length_le
          have := decision_bound (endpoint 0 p) b
          omega
        refine le_trans (Nat.cast_le.mpr (Nat.add_le_add (hu'' _ hp he) hl)) ?_
        rw [hm]
        exact Nat.floor_le (by exact (Nat.cast_nonneg _).trans h₁)


/-- Encoding a finite set of real starting rewards by a deterministic prefix.
The shift can be made arbitrarily large.  At each site the number of repeats
is chosen from the best score already attainable there, so rewards rounded at
previous sites cause no cumulative error. -/
theorem encode (J : Prizes) :
    ∃ (P : ℕ) (C : Box → ℝ) (v : Box → History), ∀ B,
      (∀ i ∈ J.indices, (P:ℝ) + B.card ≤ J.reward i + C B) ∧
      Encodes J J.indices P (C B) (v B) := by
  obtain ⟨r,hr⟩ := base_word J J.indices
  obtain ⟨i,_,hi⟩ := J.indices.exists_min_image J.reward J.nonempty
  let C (B : Box) := (r.length:ℝ) + B.card - J.reward i
  have hC (B : Box) (j : ℤ) (hj : j ∈ J.indices) :
      (r.length:ℝ) + B.card ≤ J.reward j + C B := by
    unfold C
    linarith only [hi j hj]
  choose v _ hv using fun B : Box => build_word J hr
    (fun j hj => (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hC B j hj))
    J.indices (Finset.Subset.refl _)
  exact ⟨r.length,C,v,fun B => ⟨hC B,hv B⟩⟩

end
end KPZ.Encounter
