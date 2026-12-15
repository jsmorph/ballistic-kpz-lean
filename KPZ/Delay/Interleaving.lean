module

public import KPZ.Delay.Slice
public import KPZ.Delay.Commute

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {d j : ℤ} {k l M : ℕ} {p q r a c a' c' s w : History} {i : Bool} {b : ℝ} {B R : Box}

theorem First.transfer (h : First d i j (p ++ a) (c ++ q) k l)
    (hj : j ∈ B) (hy : neighbor i j ∈ B)
    (ha : restrict B a = restrict B a') (hc : restrict B c = restrict B c')
    (he : restrict (R \ B) (a ++ j::c) = restrict (R \ B) (a' ++ j::c'))
    (hf : Split B R (a ++ j::c)) (hg : Split B R (a' ++ j::c')) :
    First d i j (p ++ a') (c' ++ q) k l := by
  have h₁ := hf.part (List.sublist_append_left _ _)
  have h₂ := hg.part (List.sublist_append_left _ _)
  have h₃ := hf.part ((List.sublist_cons_of_sublist _ (List.Sublist.refl c)).trans
    (List.sublist_append_right _ _))
  have h₄ := hg.part ((List.sublist_cons_of_sublist _ (List.Sublist.refl c')).trans
    (List.sublist_append_right _ _))
  have h₅ : restrict B (a ++ j::c) = restrict B (a' ++ j::c') := by
    simp only [restrict_append,restrict_cons,hj,↓reduceIte,ha,hc]
  have hb := hf.whole hg h₅ he p q
  simp only [List.append_assoc,List.cons_append] at hb
  have hx (x y : ℤ) (n : ℕ) (hm : y ∈ B) : Leg (p ++ a) x y n ↔ Leg (p ++ a') x y n := by
    rw [h₁.arrive hm,h₂.arrive hm,ha]
  refine ⟨(hx _ _ _ hj).mp h.jump,(hx _ _ _ hy).mp h.wait,?_,?_,
    mt (hx _ _ _ hj).mpr h.strictJump,mt (hx _ _ _ hy).mpr h.strictWait⟩
  · have hjump := h.ej
    rw [List.append_assoc,hb,h₃.future hy,hc,← h₄.future hy] at hjump
    rwa [List.append_assoc]
  · have hwait := h.ew
    rw [List.append_assoc,hb,h₃.future hy,hc,← h₄.future hy] at hwait
    rwa [List.append_assoc]

theorem filter_double (h : restrict B w = a ++ j :: d :: d :: c) :
    ∃ u v s t, w = u ++ j::(s ++ d::(t ++ d::v)) ∧
      restrict B u = a ∧ restrict B v = c ∧ restrict B s = [] ∧ restrict B t = [] := by
  obtain ⟨x,y,rfl,hx,hy⟩ := List.filter_eq_append_iff.mp h
  obtain ⟨y,z,rfl,h0,_,hz⟩ := List.filter_eq_cons_iff.mp hy
  obtain ⟨s,z,rfl,hs,_,hz⟩ := List.filter_eq_cons_iff.mp hz
  obtain ⟨t,v,rfl,ht,_,hv⟩ := List.filter_eq_cons_iff.mp hz
  exact ⟨x ++ y,v,s,t,by simp,by rw [restrict_append,show restrict B y = [] from List.filter_eq_nil_iff.mpr h0,List.append_nil]; exact hx,
    hv,List.filter_eq_nil_iff.mpr hs,List.filter_eq_nil_iff.mpr ht⟩

theorem block_free (h : restrict B s = []) (hx : j ∈ B) : j ∉ s :=
  fun e => by simpa [h] using (mem_restrict.mpr ⟨e,hx⟩)

end
end KPZ.Delay
