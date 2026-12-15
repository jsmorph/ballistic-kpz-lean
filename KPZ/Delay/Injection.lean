module

public import KPZ.Delay.Atoms

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {M L : ℕ} {B R : Box} {v w : History} {e : ℤ}

theorem support (B : Box) (t : ℝ≥0) :
    ∀ᵐ r ∂historyLaw B t, ∀ i ∈ r, i ∈ B := by
  have h : MeasurePreserving (restrict B) (historyLaw B t) (historyLaw B t) :=
    ⟨.of_discrete,restrict_historyLaw le_rfl t⟩
  rw [← h.map_eq]
  exact ae_map_iff (by exact Measurable.of_discrete.aemeasurable) .of_discrete |>.mpr
    (Eventually.of_forall fun _ _ hi => (mem_restrict.mp hi).2)

def split (B R : Box) (r : History) := (restrict B r,restrict (R \ B) r)

theorem split_law (hB : B ⊆ R) (t : ℝ≥0) :
    MeasurePreserving (split B R) (historyLaw R t)
      ((historyLaw B t).prod (historyLaw (R \ B) t)) := by
  have h := split_historyLaw (Finset.disjoint_sdiff (s := B) (t := R)) t
  rw [Finset.union_sdiff_of_subset hB] at h
  exact h

theorem charge (he : e ∉ R) (hB : B ⊆ R) (A E : Set History)
    (h : ∀ r ∈ A, (∀ i ∈ r, i ∈ R) → (restrict B r).length ≤ L ∧
      ∃ v, (∀ i ∈ v, i ∈ insert e B) ∧ v.length = (restrict B r).length + 2 ∧
        restrict B v = restrict B r ∧
        ∀ w, restrict (insert e B) w = v → restrict (R \ B) w = restrict (R \ B) r → w ∈ E) :
    (historyLaw R 1).real A ≤ cost L * (historyLaw (insert e R) 1).real E := by
  let C := R \ B
  let a := split B R '' {r | r ∈ A ∧ ∀ i ∈ r, i ∈ R}
  let f := fun w => (restrict (insert e B) w,restrict C w)
  let b := {x : History × History | ∀ w, f w = x → w ∈ E}
  let F := fun x : History × History => (restrict B x.1,x.2)
  have h₁ : (historyLaw R 1).real A ≤ ((historyLaw B 1).prod (historyLaw C 1)).real a := by
    rw [← (split_law hB 1).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
    apply ENNReal.toReal_mono (by finiteness)
    apply measure_mono_ae
    filter_upwards [support R 1] with r hr
    exact fun (h : r ∈ A) => ⟨r,⟨h,hr⟩,rfl⟩
  have h₂ : ((historyLaw (insert e B) 1).prod (historyLaw C 1)).real b ≤
      (historyLaw (insert e R) 1).real E := by
    have hs : insert e R \ insert e B = C := by ext i; simp [C]; grind
    have hf : MeasurePreserving f (historyLaw (insert e R) 1)
        ((historyLaw (insert e B) 1).prod (historyLaw C 1)) := by
      have hg := split_law (Finset.insert_subset_insert e hB) 1
      unfold split at hg
      rw [hs] at hg
      exact hg
    rw [← hf.measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
    exact measureReal_mono fun w hw => (show f w ∈ b from hw) w rfl
  refine h₁.trans ((atoms (cost_pos L).le a b F ?_).trans
    (mul_le_mul_of_nonneg_left h₂ (cost_pos L).le))
  rintro _ ⟨r,⟨hr,hR⟩,rfl⟩
  obtain ⟨hle,v,hv,heq,hv',hh⟩ := h r hr hR
  refine ⟨(v,restrict C r),?_,Prod.ext hv' rfl,
    inserted_atom (fun hx => he (hB hx)) (fun _ hi => (mem_restrict.mp hi).2) hv hle heq⟩
  intro w hw
  exact hh w (congrArg Prod.fst hw) (congrArg Prod.snd hw)

end
end KPZ.Delay
