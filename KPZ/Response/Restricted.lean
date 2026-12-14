module

public import KPZ.Response.GaussianWalk
public import KPZ.Response.Gain

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium

/-- Every visited site, including both endpoints, lies in the prescribed box. -/
def inside (A : Box) (i : ℤ) : List Move → Prop
  | [] => i ∈ A
  | a :: w => i ∈ A ∧ inside A (a.dest i) w

variable {A : Box} {i : ℤ} {w : List Move} {r : History}

theorem inside.endpoint_mem (h : inside A i w) : endpoint i w ∈ A := by
  induction w generalizing i with
  | nil => exact h
  | cons a w ih => exact ih (show i ∈ A ∧ inside A (a.dest i) w from h).2

theorem inside.cut {u v : List Move} (h : inside A i (u++v)) : endpoint i u ∈ A := by
  induction u generalizing i with
  | nil =>
    cases v with
    | nil => exact h
    | cons a v => exact (show i ∈ A ∧ inside A (a.dest i) v from h).1
  | cons a u ih => exact ih (show i ∈ A ∧ inside A (a.dest i) (u++v) from h).2

theorem inside.restrict (h : inside A i w) (p : Path r i w) : Path (KPZ.restrict A r) i w := by
  induction p with
  | nil => exact .nil _
  | skip he _ ih =>
    rw [restrict_cons]
    split
    · exact .skip he (ih h)
    · exact ih h
  | act a _ ih =>
    rw [inside] at h
    rw [restrict_cons,ite_eq_left h.1]
    exact .act a (ih h.2)

theorem inside.of_length {R : ℕ} (h : window i w.length ⊆ window 0 R) :
    inside (window 0 R) i w := by
  induction w generalizing i with
  | nil => exact h (by simp)
  | cons a w ih =>
    refine ⟨h (by simp),ih ?_⟩
    intro j hj
    apply h
    rw [mem_window] at hj ⊢
    cases a <;> simp only [Move.dest,List.length_cons] at * <;> omega

def feasible (R : ℕ) (r : History) (q : ℤ × ℕ) : Prop :=
  ∃ w, Path r.reverse 0 w ∧ inside (window 0 R) 0 w ∧ endpoint 0 w = q.1 ∧ score w = q.2

def choices (R : ℕ) (r : History) := window 0 R ×ˢ Finset.range (r.length+1)

theorem choices_nonempty (R : ℕ) (r : History) : (choices R r).Nonempty :=
  ⟨(0,0), by simp [choices]⟩

open Classical in
def value (t : ℝ≥0) (R : ℕ) (floor : ℝ) (r : History) (q : ℤ × ℕ) (x : Heights) : ℝ :=
  if feasible R r q then walk q.1 x + q.2 - speed*t else floor

/-- The path-restricted gain at zero with the deterministic alternative of (sr-loc). -/
def restricted (t : ℝ≥0) (R : ℕ) (floor : ℝ) (x : Heights) (r : History) :=
  max floor ((choices R r).sup' (choices_nonempty R r) (fun q => value t R floor r q x))

@[fun_prop] theorem measurable_restricted (t : ℝ≥0) (R : ℕ) (floor : ℝ) :
    Measurable (fun p : Heights × History => restricted t R floor p.1 p.2) := by
  apply measurable_from_prod_countable_left
  intro r
  have he : (fun x => restricted t R floor x r) = fun x =>
      max floor ((choices R r).sup' (choices_nonempty R r) (value t R floor r) x) := by
    funext x
    rw [Finset.sup'_apply]
    rfl
  rw [he]
  apply measurable_const.max
  apply Finset.measurable_sup'
  intro q _
  unfold value
  by_cases h : feasible R r q <;> simp only [h,ite_true,ite_false] <;> fun_prop

theorem le_restricted (t : ℝ≥0) {R : ℕ} (floor : ℝ) (x : Heights)
    (hp : Path r.reverse 0 w) (hi : inside (window 0 R) 0 w) :
    walk (endpoint 0 w) x + score w - speed*t ≤ restricted t R floor x r := by
  let q := (endpoint 0 w,score w)
  have hq : q ∈ choices R r := by
    have hl := hp.length_le
    rw [List.length_reverse] at hl
    have he := decision_bound 0 w
    exact Finset.mem_product.mpr ⟨hi.endpoint_mem,Finset.mem_range.mpr (by dsimp [q]; omega)⟩
  have hf : feasible R r q := ⟨w,hp,hi,rfl,rfl⟩
  exact le_max_of_le_right (by
    apply le_trans _ (Finset.le_sup' (fun a => value t R floor r a x) hq)
    rw [value,ite_eq_left hf])

theorem restricted_le_of_paths (t : ℝ≥0) (R : ℕ) (floor : ℝ) (x : Heights) {u : ℝ}
    (h : ∀ w, Path r.reverse 0 w → inside (window 0 R) 0 w →
      walk (endpoint 0 w) x + score w - speed*t ≤ u) :
    restricted t R floor x r ≤ max floor u := by
  apply max_le (le_max_left _ _)
  apply Finset.sup'_le
  intro q _
  unfold value
  split
  next hf =>
    obtain ⟨w,p,hi,he,hs⟩ := hf
    apply le_max_of_le_right
    rw [← he,← hs]
    exact h w p hi
  next => exact le_max_left _ _

theorem restricted_le (t : ℝ≥0) (R : ℕ) (floor : ℝ) (x : Heights) {ω : Slice} (hω : Regular ω) :
    restricted t R floor x (ω (window 0 R)) ≤ max floor (gain walk t 0 (x,ω)) := by
  apply restricted_le_of_paths
  intro w p _
  have hp := path_le_evolution (fun j => walk j x) hω p
  simpa only [gain,output,walk_zero,sub_zero] using sub_le_sub hp (le_refl (speed*t))

theorem restricted_of_inside (t : ℝ≥0) {R : ℕ} (floor : ℝ) (x : Heights)
    {ω : Slice} (hω : Regular ω) {B : Box} (hB : window 0 R ⊆ B)
    (hp : Path (reverse ω B) 0 w) (hi : inside (window 0 R) 0 w)
    (he : evolution (fun j => walk j x) ω 0 = walk (endpoint 0 w) x + score w) :
    restricted t R floor x (ω (window 0 R)) = max floor (gain walk t 0 (x,ω)) := by
  apply le_antisymm (restricted_le _ _ _ _ hω)
  apply max_le (le_max_left _ _)
  have hp' := hi.restrict hp
  rw [hω.1 _ _ hB] at hp'
  simp only [gain,output,he,walk_zero,sub_zero]
  exact le_restricted t floor x hp' hi

end Response

end
end KPZ
