module

public import KPZ.Response.Deleted
public import KPZ.Response.FinitePanels
public import KPZ.Response.Excursion

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Harris ProbabilityTheory

namespace Ramp

open Exposure Usable Calibration

variable {n : ℕ} {x : Chain n} {k : Fin n → ℕ} {r : Sequence n}

def cuts (z : ℤ) (w : Itinerary n) : Chain n :=
  fun i => endpoint z ((List.ofFn w).take i.val).flatten

@[simp] theorem cuts_start (z : ℤ) (w : Itinerary n) : cuts z w 0 = z := rfl

@[simp] theorem cuts_last (z : ℤ) (w : Itinerary n) :
    cuts z w (Fin.last n) = endpoint z (joined w) := by
  rw [cuts,Fin.val_last,List.take_of_length_le (by simp)]
  rfl

theorem cuts_next (z : ℤ) (w : Itinerary n) (i : Fin n) :
    cuts z w i.succ = endpoint (cuts z w i.castSucc) (w i) := by
  have h : i.val < (List.ofFn w).length := by simp
  rw [cuts,Fin.val_succ,List.take_succ_eq_append_getElem h,List.flatten_append,
    List.flatten_singleton,List.getElem_ofFn,endpoint_append]
  rfl

theorem cuts_steps {z : ℤ} {w : Itinerary n} (h : Follows z w r) :
    Steps (cuts z w) (fun i => score (w i)) r :=
  fun i => ⟨w i,h i,(cuts_next _ _ _).symm,rfl⟩

theorem cuts_visits (z : ℤ) (w : Itinerary n) (i : Fin (n+1)) :
    visits z (joined w) (cuts z w i) := by
  refine ⟨_,((List.ofFn w).drop i.val).flatten,?_,rfl⟩
  rw [← List.flatten_append,List.take_append_drop]
  rfl

theorem cuts_score (w : Itinerary n) : (score (joined w) : ℝ) = ∑ i, (score (w i) : ℝ) := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [joined_succ,score_append,Nat.cast_add,Fin.sum_univ_succ,ih]
    rfl

theorem assemble (h : Steps x k r) :
    ∃ w, Path (joined r) (x 0) w ∧ endpoint (x 0) w = x (Fin.last n) ∧ score w = ∑ i, k i := by
  induction n with
  | zero =>
    rw [joined_zero]
    exact ⟨[],.nil _,rfl,by simp [score]⟩
  | succ n ih =>
    obtain ⟨a,ha,he,hk⟩ := h 0
    have ht : Steps (Fin.tail x) (Fin.tail k) (Fin.tail r) := fun i => h i.succ
    obtain ⟨b,hb,hd,hj⟩ := ih ht
    change Path _ (x (0 : Fin (n+1)).succ) b at hb
    change Path _ (x 0) a at ha
    change endpoint (x 0) a = x (0 : Fin (n+1)).succ at he
    rw [joined_succ]
    refine ⟨a ++ b,ha.append (by rwa [he]),?_,?_⟩
    · rw [endpoint_append,he]
      exact hd
    · rw [score_append,hk,hj,Fin.sum_univ_succ]
      rfl

theorem alternate (h : Steps x k r) {i : Fin n} {s : History} {v : List Move}
    (hv : Path s (x i.castSucc) v) (he : endpoint (x i.castSucc) v = x i.succ) :
    Steps x (Function.update k i (score v)) (Function.update r i s) := by
  intro j
  by_cases hji : j = i
  · subst j
    rw [Function.update_self,Function.update_self]
    exact ⟨v,hv,he,rfl⟩
  rw [Function.update_of_ne hji,Function.update_of_ne hji]
  exact h j

theorem replace_sum (k : Fin n → ℕ) (i : Fin n) (a : ℕ) :
    (∑ j, Function.update k i a j) + k i = (∑ j, k j) + a := by
  have h := Finset.sum_update_of_mem (Finset.mem_univ i) k (k i)
  rw [Function.update_eq_self] at h
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),h]
  omega

namespace Exterior

def Through (e : Exterior) (r : Sequence n) (A : ℝ) (z : ℤ) (w : List Move) :=
  Path (joined r) z w ∧ ∃ a b, Path e.first e.start a ∧ endpoint e.start a = z ∧
    Path e.last (endpoint z w) b ∧ e.full r ≤ (score (a ++ w ++ b) : ℝ) + A/2

variable {e : Exterior} {z : ℤ} {A : ℝ} {w : List Move}

theorem Through.avoids (h : e.Through r A z w) {D : Box} (hd : inside D z w) :
    e.full r ≤ e.deleted D r + A/2 := by
  obtain ⟨hw,a,b,ha,rfl,hb,hl⟩ := h
  exact hl.trans (add_le_add_left (Nat.cast_le.mpr
    ((ha.append (hd.restrict hw)).append (by rw [endpoint_append]; exact hb)).le_best) _)

theorem Through.improves (h : e.Through r A z w) {s : Sequence n} {v : List Move}
    (hA : 0 ≤ A) (hv : Path (joined s) z v) (he : endpoint z v = endpoint z w)
    (hi : score w + 2*A ≤ score v) : e.full r + A ≤ e.full s := by
  obtain ⟨_,a,b,ha,rfl,hb,hl⟩ := h
  have hp := (ha.append hv).append (q := b) (s := e.last) (by rwa [endpoint_append,he])
  apply le_trans _ (Nat.cast_le.mpr hp.le_best)
  simp only [score_append,Nat.cast_add] at hl ⊢
  linarith only [hi,hl,hA]

theorem Through.substitute {u : Itinerary n} (h : e.Through r A z (joined u)) (hf : Follows z u r)
    {i : Fin n} {s : History} {v : List Move}
    (hA : 0 ≤ A) (hv : Path s (cuts z u i.castSucc) v)
    (he : endpoint (cuts z u i.castSucc) v = cuts z u i.succ)
    (hi : score (u i) + 2*A ≤ score v) :
    e.full r + A ≤ e.full (Function.update r i s) := by
  obtain ⟨q,hq,hq',hs⟩ := assemble (alternate (cuts_steps hf) hv he)
  rw [cuts_start] at hq hq'
  rw [cuts_last] at hq'
  apply h.improves hA hq hq'
  rw [hs,cuts_score]
  have hu := replace_sum (fun j => score (u j)) i (score v)
  have ht := congrArg (Nat.cast (R := ℝ)) hu
  push_cast at ht ⊢
  linarith only [hi,ht]

end Exterior

end Ramp

end Response

end
end KPZ
