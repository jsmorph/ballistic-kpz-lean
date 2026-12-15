module

public import KPZ.Response.SelectRings

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Rings

/-- Two subwords of a history with no shared occurrence of any letter. -/
inductive Separate : History → History → History → Prop
  | nil : Separate [] [] []
  | skip {r s t : History} (a : ℤ) : Separate r s t → Separate (a :: r) s t
  | left {r s t : History} (a : ℤ) : Separate r s t → Separate (a :: r) (a :: s) t
  | right {r s t : History} (a : ℤ) : Separate r s t → Separate (a :: r) s (a :: t)

variable {r s t : History}

theorem Separate.sublist (h : Separate r s t) : s.Sublist r ∧ t.Sublist r := by
  induction h with
  | nil => exact ⟨.slnil,.slnil⟩
  | skip a _ ih => exact ⟨ih.1.cons _,ih.2.cons _⟩
  | left a _ ih => exact ⟨ih.1.cons_cons _,ih.2.cons _⟩
  | right a _ ih => exact ⟨ih.1.cons _,ih.2.cons_cons _⟩

theorem Separate.append {r' s' t' : History} (h : Separate r s t) (h' : Separate r' s' t') :
    Separate (r ++ r') (s ++ s') (t ++ t') := by
  induction h with
  | nil => exact h'
  | skip a _ ih => exact .skip a ih
  | left a _ ih => exact .left a ih
  | right a _ ih => exact .right a ih

theorem Separate.all_left (r : History) : Separate r r [] := by
  induction r with
  | nil => exact .nil
  | cons a _ ih => exact .left a ih

theorem Separate.all_right (r : History) : Separate r [] r := by
  induction r with
  | nil => exact .nil
  | cons a _ ih => exact .right a ih

open scoped Classical

variable {ι : Type}

def selected (f : ι → History) (T : Set ι) (i : ι) := if i ∈ T then f i else []

theorem Separate.allocate {l : List ι} {f : ι → History}
    (h : Separate (l.flatMap f) s t) (hl : l.Nodup) (hf : ∀ i, (f i).length ≤ 1) :
    ∃ T : Set ι, (∀ i ∈ T, i ∈ l) ∧ s.Sublist (l.flatMap (selected f T)) ∧
      t.Sublist (l.flatMap (selected f Tᶜ)) := by
  induction l generalizing s t with
  | nil => cases h; exact ⟨∅,by simp,.slnil,.slnil⟩
  | cons a l ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    have hT {T : Set ι} (h : ∀ i ∈ T, i ∈ l) : a ∉ T := fun ha' => ha (h a ha')
    have h₁ (T : Set ι) : l.flatMap (selected f (insert a T)) = l.flatMap (selected f T) :=
      List.flatMap_congr fun i hi => by
        have hn : i ≠ a := by rintro rfl; contradiction
        simp [selected,hn]
    have h₂ (T : Set ι) :
        l.flatMap (selected f (insert a T)ᶜ) = l.flatMap (selected f Tᶜ) :=
      List.flatMap_congr fun i hi => by
        have hn : i ≠ a := by rintro rfl; contradiction
        simp [selected,hn]
    rcases (hf a).eq_or_lt with he|he
    · obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp he
      rw [hb,List.singleton_append] at h
      cases h with
      | skip _ h =>
        obtain ⟨T,ht,hs,hv⟩ := ih h hl
        refine ⟨T,fun i hi => List.mem_cons_of_mem _ (ht i hi),?_,?_⟩
        · simpa [selected,hT ht] using hs
        · simpa [selected,hT ht,hb] using hv.cons b
      | left _ h =>
        obtain ⟨T,ht,hs,hv⟩ := ih h hl
        refine ⟨insert a T,?_,?_,?_⟩
        · rintro i (rfl|hi)
          · exact List.mem_cons_self
          exact List.mem_cons_of_mem _ (ht i hi)
        · rw [List.flatMap_cons,h₁]
          simpa [selected,hb] using hs.cons_cons b
        · rw [List.flatMap_cons,h₂]
          simpa [selected] using hv
      | right _ h =>
        obtain ⟨T,ht,hs,hv⟩ := ih h hl
        refine ⟨T,fun i hi => List.mem_cons_of_mem _ (ht i hi),?_,?_⟩
        · simpa [selected,hT ht] using hs
        · simpa [selected,hT ht,hb] using hv.cons_cons b
    · have hb := List.length_eq_zero_iff.mp (show (f a).length = 0 by omega)
      rw [hb,List.nil_append] at h
      obtain ⟨T,ht,hs,hv⟩ := ih h hl
      refine ⟨T,fun i hi => List.mem_cons_of_mem _ (ht i hi),?_,?_⟩
      · simpa [selected,hT ht] using hs
      · simpa [selected,hT ht,hb] using hv

end Rings

end Coordinates

end Response

end
end KPZ
