module

public import KPZ.Deposition
public import KPZ.Words
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace KPZ

def depth : History → ℤ → ℕ
  | [], _ => 0
  | i :: r, x =>
    if i = x then max (max (depth r (x-1)) (depth r x)) (depth r (x+1)) + 1
    else depth r x

def best (r : History) (x : ℤ) : ℕ := evolve 1 (fun _ => 0) r.reverse x

variable {r s : History} {x : ℤ} {w : List Move}

theorem Path.le_depth (h : Path r x w) : w.length ≤ depth r x := by
  induction h with
  | nil => exact le_rfl
  | skip ne _ ih => simpa [depth,ne] using ih
  | act a _ ih =>
    cases a <;> simp [depth, Move.dest] at * <;> omega

theorem depth_attained (r : History) (x : ℤ) :
    ∃ w, Path r x w ∧ depth r x = w.length := by
  induction r generalizing x with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons i r ih =>
    rw [depth]
    split
    next eq =>
      subst i
      rcases max_choice (max (depth r (x-1)) (depth r x)) (depth r (x+1)) with h|h
      · rw [h]
        rcases max_choice (depth r (x-1)) (depth r x) with g|g
        · obtain ⟨w,p,hw⟩ := ih (x-1)
          exact ⟨.left :: w,.act .left p,by rw [g,hw];rfl⟩
        · obtain ⟨w,p,hw⟩ := ih x
          exact ⟨.stay :: w,.act .stay p,by rw [g,hw];rfl⟩
      · obtain ⟨w,p,hw⟩ := ih (x+1)
        exact ⟨.right :: w,.act .right p,by rw [h,hw];rfl⟩
    next ne =>
      obtain ⟨w,p,hw⟩ := ih x
      exact ⟨_,.skip ne p,hw⟩

theorem Path.le_best (h : Path r x w) : score w ≤ best r x := by
  simpa [best] using h.le_height (1 : ℕ) (fun _ => 0)

theorem best_attained (r : History) (x : ℤ) :
    ∃ w, Path r x w ∧ best r x = score w := by
  simpa [best] using height_attained (1 : ℕ) (fun _ => 0) r x

theorem best_le_depth (r : History) (x : ℤ) : best r x ≤ depth r x := by
  obtain ⟨w,h,eq⟩ := best_attained r x
  have := decision_bound x w
  have := h.le_depth
  omega

theorem depth_mono (h : r.Sublist s) (x : ℤ) : depth r x ≤ depth s x := by
  obtain ⟨_,p,e⟩ := depth_attained r x
  obtain ⟨_,q,_,_,le⟩ := p.insert h
  exact e.le.trans (le.trans q.le_depth)

theorem best_mono (h : r.Sublist s) (x : ℤ) : best r x ≤ best s x := by
  obtain ⟨_,p,e⟩ := best_attained r x
  obtain ⟨_,q,_,le,_⟩ := p.insert h
  exact e.le.trans (le.trans q.le_best)

def window (x : ℤ) (n : ℕ) : Box := Finset.Icc (x-n) (x+n)

@[simp] theorem mem_window {x y : ℤ} {n : ℕ} :
    y ∈ window x n ↔ (y-x).natAbs ≤ n := by
  rw [window, Finset.mem_Icc]
  omega

theorem Path.localize {B : Box} (h : Path r x w) (hb : window x w.length ⊆ B) :
    Path (restrict B r) x w := by
  induction h with
  | nil => exact .nil _
  | @skip i x r w ne _ ih =>
    rw [restrict_cons]
    split
    · exact .skip ne (ih hb)
    · exact ih hb
  | @act x r w a _ ih =>
    have hx : x ∈ B := hb (by simp)
    rw [restrict_cons,ite_eq_left hx]
    apply Path.act
    apply ih
    intro y hy
    apply hb
    rw [mem_window] at hy ⊢
    cases a <;> simp only [Move.dest,List.length_cons] at * <;> omega

end KPZ
