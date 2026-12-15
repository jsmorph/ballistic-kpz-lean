module

public import KPZ.Delay.Frontier

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {M n : ℕ} {d x y z : ℤ} {p q r : History} {i : Bool} {b : ℝ}

def extra (M : ℕ) : ℤ := -(M:ℤ)-1

def extended (M : ℕ) : Box := insert (extra M) (window 0 M)

theorem extra_out (M : ℕ) : extra M ∉ window 0 M := by
  rw [mem_window]
  unfold extra
  omega

theorem extended_iff : x ∈ extended M ↔ extra M ≤ x ∧ x ≤ M := by
  simp only [extended,Finset.mem_insert,mem_window,extra]
  omega

open Classical in
def leftSet (M : ℕ) (d : ℤ) (b : ℝ) (p : History) :=
  insert (extra M) ((window 0 M).filter fun x => ∃ k, Leads d b p false x k)

theorem leftSet_iff :
    x ∈ leftSet M d b p ↔ x = extra M ∨ x ∈ window 0 M ∧ ∃ k, Leads d b p false x k := by
  simp only [leftSet,Finset.mem_insert,Finset.mem_filter]

def cut (M : ℕ) (d : ℤ) (b : ℝ) (p : History) :=
  (leftSet M d b p).max' ⟨_,leftSet_iff.mpr (Or.inl rfl)⟩

theorem cut_mem (M : ℕ) (d : ℤ) (b : ℝ) (p : History) :
    cut M d b p ∈ leftSet M d b p := Finset.max'_mem _ _

theorem cut_ext (M : ℕ) (d : ℤ) (b : ℝ) (p : History) :
    cut M d b p ∈ extended M := by
  exact Finset.mem_insert.mpr ((leftSet_iff.mp (cut_mem M d b p)).imp_right And.left)

theorem Leads.left (h : Leads d b p false x n) (hx : x ∈ window 0 M) :
    x ≤ cut M d b p := (leftSet M d b p).le_max' _ (leftSet_iff.mpr (.inr ⟨hx,n,h⟩))

theorem Leads.right (h : Leads d b p true x n) (hd : 0 < d) (hx : x ∈ window 0 M) :
    cut M d b p < x := by
  rcases leftSet_iff.mp (cut_mem M d b p) with he|⟨_,m,hm⟩
  · rw [he]
    rw [mem_window] at hx
    unfold extra
    omega
  exact hm.ordered h hd

def send (M : ℕ) (z x : ℤ) := if x = extra M then z else if x ≤ z then x-1 else x

theorem Leads.send_eq (h : Leads d b p i x n) (hd : 0 < d) (hx : x ∈ window 0 M) :
    send M (cut M d b p) x = shift i x := by
  have he : x ≠ extra M := fun h => extra_out M (h ▸ hx)
  cases i
  · simp [send,he,h.left hx,shift]
  · simp [send,he,(h.right hd hx).not_ge,shift]

theorem send_mem (hz : z ∈ extended M) (hx : x ∈ extended M) :
    send M z x ∈ extended M := by
  simp only [extended_iff,send] at *
  split_ifs <;> omega

theorem send_sum (hz : z ∈ extended M) {E : Type} [AddCommMonoid E] (f : ℤ → E) :
    ∑ x ∈ extended M, f (send M z x) = ∑ y ∈ extended M, f y := by
  let inverse := fun y => if y = z then extra M else if y < z then y+1 else y
  refine Finset.sum_bij' (fun x _ => send M z x) (fun y _ => inverse y)
    (fun _ h => send_mem hz h) ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals
    intro i hi
    simp only [extended_iff,inverse,send] at *
    split_ifs <;> omega

def relabel (M : ℕ) (d : ℤ) (b : ℝ) (p : History) : History → History
  | [] => []
  | x :: r => send M (cut M d b p) x ::
      relabel M d b (p ++ restrict (window 0 M) [x]) r

theorem relabel_append (M : ℕ) (d : ℤ) (b : ℝ) (p q r : History) :
    relabel M d b p (q ++ r) =
      relabel M d b p q ++ relabel M d b (p ++ restrict (window 0 M) q) r := by
  induction q generalizing p with
  | nil => simp [relabel]
  | cons x q ih => simp [relabel,ih,List.append_assoc,restrict_cons]; split <;> simp

theorem relabel_sum (M : ℕ) (d : ℤ) (b : ℝ) (p : History) (n : ℕ)
    {E : Type} [AddCommMonoid E] (f : History → E) :
    ∑ r ∈ words (extended M) n, f (relabel M d b p r) =
      ∑ r ∈ words (extended M) n, f r := by
  induction n generalizing p f with
  | zero => simp [words,relabel]
  | succ n ih =>
    rw [words_sum_succ,words_sum_succ]
    simp only [relabel]
    conv_lhs =>
      arg 2
      ext x
      rw [ih _ (fun r => f (send M (cut M d b p) x :: r))]
    exact send_sum (cut_ext M d b p) (fun y => ∑ r ∈ words (extended M) n, f (y::r))

end
end KPZ.Delay
