module

public import KPZ.Response.SparseBins

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

theorem flatten_sublist {n : ℕ} {f g : Fin n → History} (h : ∀ i, (f i).Sublist (g i)) :
    (List.ofFn f).flatten.Sublist (List.ofFn g).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.flatten_cons,List.flatten_cons]
    exact (h 0).append (ih fun i => h i.succ)

theorem flatten_refine {n : ℕ} (f : Fin (2^(n+1)) → History) :
    (List.ofFn f).flatten =
      (List.ofFn fun i : Fin (2^n) => f (left i) ++ f (right i)).flatten := by
  rw [List.ofFn_congr (pow_succ' 2 n),List.ofFn_mul',List.flatten_flatten,List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,
    List.flatten_nil,List.append_nil]
  rfl

def approximation (y : Input) (s t : ℝ) (m : ℤ) (B : Box) (n : ℕ) :=
  (List.ofFn (piece y s t m B n)).flatten

private def whole (y : Input) (m : ℤ) (B : Box) (n : ℕ) :=
  (List.ofFn fun j : Fin (2^n) => atom B (cell y m B n j)).flatten

variable {y w : Input} {m : ℤ} {B : Box} {n : ℕ}

private theorem whole_bound (y : Input) (s t : ℝ) (m : ℤ) (B : Box) (n : ℕ) :
    (approximation y s t m B n).length ≤ (whole y m B n).length := by
  apply List.Sublist.length_le
  apply flatten_sublist
  intro i
  unfold piece
  split
  · exact List.Sublist.refl _
  exact List.nil_sublist _

theorem Regular.atom_refine (hy : Regular y) (j : Fin (2^n)) (h : Sparse (cell y m B n j)) :
    atom B (cell y m B n j) =
      atom B (cell y m B (n+1) (left j)) ++ atom B (cell y m B (n+1) (right j)) := by
  have he : cell y m B n j = cell y m B (n+1) (left j) + cell y m B (n+1) (right j) :=
    funext fun i => congrFun (hy.merge n (m,i.val)) j
  rw [he] at h ⊢
  exact atom_add h

private theorem Regular.whole_eq (hy : Regular y) (h : ∀ j, Sparse (cell y m B n j)) :
    whole y m B (n+1) = whole y m B n := by
  rw [whole,whole,flatten_refine]
  exact congrArg (fun f => (List.ofFn f).flatten) (funext fun i => (hy.atom_refine i (h i)).symm)

theorem Regular.refine_sublist (hy : Regular y) (s t : ℝ) (h : ∀ j, Sparse (cell y m B n j)) :
    (approximation y s t m B n).Sublist (approximation y s t m B (n+1)) := by
  rw [approximation,approximation,flatten_refine]
  apply flatten_sublist
  intro j
  by_cases hg : s ≤ date m n j ∧ date m n (j.val+1) ≤ t
  · have ha := (bins_positive (n+1) (m,left j)).le
    have hb := (bins_positive (n+1) (m,right j)).le
    change date m (n+1) (2*j.val) ≤ date m (n+1) (2*j.val+1) at ha
    change date m (n+1) (2*j.val+1) ≤ date m (n+1) (2*j.val+1+1) at hb
    rw [date_coarse] at ha
    rw [show 2*j.val+1+1 = 2*(j.val+1) by omega,date_coarse] at hb
    have hl : s ≤ date m (n+1) (left j) ∧ date m (n+1) ((left j).val+1) ≤ t :=
      ⟨by simpa only [left,date_coarse] using hg.1,hb.trans hg.2⟩
    have hr : s ≤ date m (n+1) (right j) ∧ date m (n+1) ((right j).val+1) ≤ t :=
      ⟨hg.1.trans ha,by simpa only [right,show 2*j.val+1+1 = 2*(j.val+1) by omega,
        date_coarse] using hg.2⟩
    rw [piece,piece,piece,ite_eq_left hg,ite_eq_left hl,ite_eq_left hr]
    change (atom B (cell y m B n j)).Sublist _
    rw [hy.atom_refine j (h j)]
    exact List.Sublist.refl _
  rw [piece,ite_eq_right hg]
  exact List.nil_sublist _

theorem Regular.stabilizes (hy : Regular y) (s t : ℝ) (m : ℤ) (B : Box) :
    ∀ᶠ n in atTop, approximation y s t m B n = unit y s t m B := by
  classical
  let a := approximation y s t m B
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hy.sparse m B)
  have hbound (n : ℕ) (hn : N ≤ n) : (a n).length ≤ (whole y m B N).length := by
    have hh : whole y m B n = whole y m B N := by
      induction hn with
      | refl => rfl
      | @step k hk ih => exact (hy.whole_eq (hN k hk)).trans ih
    exact (whole_bound y s t m B n).trans_eq (congrArg List.length hh)
  let P := fun k : ℕ => ∃ n, N ≤ n ∧ (a n).length = k
  obtain ⟨n,hn,he⟩ := Nat.findGreatest_spec (P := P) (hbound N le_rfl) ⟨N,le_rfl,rfl⟩
  have hs : ∃ r, ∀ᶠ i in atTop, a i = r := by
    refine ⟨a n,eventually_atTop.mpr ⟨n,fun i hi => ?_⟩⟩
    have hh : (a n).Sublist (a i) := by
      induction hi with
      | refl => exact List.Sublist.refl _
      | @step k hk ih => exact ih.trans (hy.refine_sublist s t (hN k (hn.trans hk)))
    exact (hh.eq_of_length_le ((Nat.le_findGreatest (P := P)
      (hbound i (hn.trans hi)) ⟨i,hn.trans hi,rfl⟩).trans_eq he.symm)).symm
  change ∀ᶠ i in atTop, a i = stable a
  rw [stable,dite_eq_left hs]
  exact hs.choose_spec

theorem Regular.unit_sublist (hy : Regular y) (hw : Regular w) (h : y ≤ w)
    (s t : ℝ) (m : ℤ) (B : Box) :
    (unit y s t m B).Sublist (unit w s t m B) := by
  obtain ⟨n,⟨he,he'⟩,hs⟩ := (((hy.stabilizes s t m B).and
    (hw.stabilizes s t m B)).and (hw.sparse m B)).exists
  rw [← he,← he']
  apply flatten_sublist
  intro j
  rw [piece,piece]
  split
  · exact atom_mono (fun i => h (m,i.val) n j) (hs j)
  exact List.Sublist.refl _

/-- Simultaneously for all intervals, every read of the smaller array
is a sublist of the read of the larger array. -/
theorem Regular.read_sublist (hy : Regular y) (hw : Regular w) (h : y ≤ w)
    (s t : ℝ) (B : Box) : (read y s t B).Sublist (read w s t B) := by
  rw [read,read]
  split
  · exact flatten_sublist fun i => hy.unit_sublist hw h s t (⌊s⌋+i.val) B
  exact List.Sublist.refl _

end Coordinates

end Response

end
end KPZ
