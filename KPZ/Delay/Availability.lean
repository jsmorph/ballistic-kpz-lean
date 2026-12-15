module

public import KPZ.Delay.Vacancy

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

variable {U M H L : ℕ} {j : ℤ} {B : Box} {r : History}

theorem missing (h : ¬Prepared H L j r) : (∀ k < H, ¬Clear j k r) ∨
    L < (restrict (window j H) r).length := by
  classical
  by_contra! hh
  obtain ⟨⟨k,hk,hc⟩,hl⟩ := hh
  have he : ∃ l, Clear j l r := ⟨k,hc⟩
  have hm : Nat.find he < H := (Nat.find_min' he hc).trans_lt hk
  have hs : window j (Nat.find he+1) ⊆ window j H :=
    fun x hx => mem_window.mpr ((mem_window.mp hx).trans hm)
  apply h
  refine ⟨_,hm,⟨Nat.find_spec he,fun _ => Nat.find_min he⟩,?_⟩
  rw [← restrict_restrict hs r]
  exact (restrict_sublist _ _).length_le.trans hl

def limit (H : ℕ) := 8*(H+1)

theorem unprepared (hB : window j (H+1) ⊆ B) :
    (historyLaw B 1).real {r | ¬ Prepared H (limit H) j r} ≤ 2*exp (-exp (-2)*H) := by
  have hx : window j H ⊆ B :=
    fun x hx => hB (mem_window.mpr ((mem_window.mp hx).trans (Nat.le_succ H)))
  have hs (k : ℕ) (hk : k < H) : shell j k ⊆ B := by
    intro x hx
    apply hB
    simp only [shell,Finset.mem_insert,Finset.mem_singleton] at hx
    rw [mem_window]
    omega
  have hw : MeasurePreserving (restrict (window j H)) (historyLaw B 1) (historyLaw (window j H) 1) :=
    ⟨.of_discrete,restrict_historyLaw hx 1⟩
  let E := {r : History | ∀ k < H, ¬ Clear j k r}
  let F := {r : History | limit H < r.length}
  have hin : {r : History | ¬ Prepared H (limit H) j r} ⊆ E ∪ (restrict (window j H)) ⁻¹' F :=
    fun _ h => missing h
  refine (measureReal_mono hin).trans ((measureReal_union_le _ _).trans ?_)
  rw [hw.measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet,two_mul]
  refine add_le_add (shell_none hs) ((length_bound _ _).trans (exp_monotone ?_))
  rw [window_card,limit]
  push_cast
  nlinarith [show exp (-2) ≤ 1 from exp_le_one_iff.mpr (by norm_num),
    Nat.cast_nonneg (α := ℝ) H]

theorem trouble_bound (hM : U + H + 1 ≤ M) :
    (historyLaw (window 0 M) 1).real (Trouble U H (limit H)) ≤
      (2*U+1:ℝ) * (2*exp (-exp (-2)*H)) := by
  have he : Trouble U H (limit H) =
      ⋃ j ∈ window 0 U, {r | ¬Prepared H (limit H) j r} := by ext; simp [Trouble]
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (2*exp (-exp (-2)*H)) ?_).trans_eq ?_)
  · intro j hj
    apply unprepared
    intro x hx
    rw [mem_window] at hj hx ⊢
    omega
  rw [nsmul_eq_mul,window_card]
  push_cast
  rfl

end
end KPZ.Delay
