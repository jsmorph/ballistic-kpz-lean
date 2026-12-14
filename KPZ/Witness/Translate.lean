module

public import KPZ.Witness.UnitLaw
public import KPZ.Translation

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

variable {A B : Box} {z x y : ℤ} {c b R K s m u p : ℝ} {rs : List History} {k n L : ℕ}

def view (A : Box) (z : ℤ) (r : History) := (restrict A r).map (Equiv.addRight z)

theorem view_law (hA : boxes (Equiv.addRight z).symm B ⊆ A) (n : ℕ) :
    MeasurePreserving (List.map (view (boxes (Equiv.addRight z).symm B) z))
      (ticks (historyLaw A 1) n) (ticks (historyLaw B 1) n) := by
  have h : MeasurePreserving (restrict (boxes (Equiv.addRight z).symm B))
      (historyLaw A 1) (historyLaw (boxes (Equiv.addRight z).symm B) 1) :=
    ⟨.of_discrete,restrict_historyLaw hA 1⟩
  exact map_ticks ((relabel_historyLaw (Equiv.addRight z).symm B 1).comp h) n

theorem undo_restrict (c R : ℝ) (z : ℤ) (r : History) :
    (restrict (band (c+z) R) (r.map (Equiv.addRight z))).map (Equiv.addRight (-z)) =
      restrict (band c R) r := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    have he : Equiv.addRight z i ∈ band (c+z) R ↔ i ∈ band c R := by
      simp [mem_band,add_sub_add_right_eq_sub]
    rw [List.map_cons,restrict_cons,restrict_cons]
    by_cases h : i ∈ band c R
    · rw [ite_eq_left (he.mpr h),ite_eq_left h,List.map_cons,ih]
      simp
    · rw [ite_eq_right (mt he.mp h),ite_eq_right h,ih]

theorem undo_tube (c b R : ℝ) (A : Box) (z : ℤ) (rs : List History) :
    ((tube (c+z) b R (rs.map (view A z))).map (Equiv.addRight (-z))).Sublist
      (tube c b R rs) := by
  induction rs generalizing c with
  | nil => exact .slnil
  | cons r rs ih =>
    rw [List.map_cons,tube_cons,tube_cons,List.map_append,add_right_comm c (z:ℝ) b]
    apply List.Sublist.append _ (ih _)
    rw [view,undo_restrict]
    exact (restrict_sublist A r).filter _

theorem undo_cross (h : Cross (c+z) b R (rs.map (view A z)) x y k) :
    Cross c b R rs (x + -z) (y + -z) k := by
  obtain ⟨hx,hy,hk⟩ := h
  rw [List.length_map,add_right_comm c (z:ℝ)] at hy
  refine ⟨?_,?_,(hk.shift (-z)).mono (undo_tube _ _ _ _ _ _)⟩
  · simpa [mem_band,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using hx
  · simpa [mem_band,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using hy

theorem undo_rare (h : RareAt z b K s (rs.map (view A z))) : RareAt 0 b K s rs := by
  obtain ⟨x,y,k,hc,he⟩ := h
  rw [List.length_map] at he
  exact ⟨_,_,k,undo_cross (c := 0) (by simpa using hc),he⟩

theorem undo_fast (h : FreeFast z b R m u (rs.map (view A z))) : FreeFast 0 b R m u rs := by
  obtain ⟨l,t,v,he,x,y,k,hc,hk⟩ := h
  obtain ⟨lt,v,rfl,hlt,rfl⟩ := List.map_eq_append_iff.mp he
  obtain ⟨l,t,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp hlt
  rw [List.length_map,add_comm (z:ℝ)] at hc
  rw [List.length_map] at hk
  refine ⟨l,t,v,rfl,x + -z,y + -z,k,?_,?_⟩
  · rw [zero_add]
    exact undo_cross hc
  · simpa [add_sub_add_right_eq_sub] using hk

theorem shift_bound {F : ℝ → List History → Prop} (B : Box) (z : ℤ)
    (hm : ∀ A rs, F z (rs.map (view A z)) → F 0 rs)
    (hp : ∀ᶠ A : Box in atTop, (grid 1 n).real {ω | F 0 (slices ω A)} ≤ p) :
    (ticks (historyLaw B 1) n).real {rs | F z rs} ≤ p := by
  obtain ⟨A,hA,hp⟩ := ((eventually_ge_atTop (boxes (Equiv.addRight z).symm B)).and hp).exists
  have he := (grid_slices 1 n A).measureReal_preimage (s := {rs | F 0 rs})
    MeasurableSet.of_discrete.nullMeasurableSet
  rw [← (view_law hA n).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  apply le_trans _ (he.ge.trans hp)
  exact measureReal_mono (fun _ => hm _ _) (measure_ne_top _ _)

theorem testsSmall {r : ℝ} (B : Box)
    (hr : ∀ᶠ A : Box in atTop, (grid 1 L).real {ω | RareTest b K s (slices ω A)} ≤ p)
    (hf : ∀ m : ℝ, m = slopePlus b ∨ m = slopeMinus b →
      ∀ᶠ A : Box in atTop, (grid 1 (3*L)).real {ω |
        FreeFast 0 b (6*s) m (r/2) (slices ω A)} ≤ p/2) : TestsSmall b s K r p L B := by
  constructor
  · intro z
    exact shift_bound (F := fun z => RareAt z b K s) B z
      (fun _ _ => undo_rare) hr
  · intro z m hm
    exact shift_bound (F := fun z => FreeFast z b (6*s) m (r/2)) B z
      (fun _ _ => undo_fast) (hf m hm)

end
end KPZ.Witness
