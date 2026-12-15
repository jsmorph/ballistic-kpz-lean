module

public import KPZ.Delay.Gain

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {x y z j : ℤ} {k l m : ℕ} {p q r s : History} {B R : Box}

def Far (x y : ℤ) := x+1 < y ∨ y+1 < x

theorem Far.symm (h : Far x y) : Far y x := Or.symm h

theorem leg_ignore_right (h : Leg (p ++ r) x y k)
    (hr : ∀ i ∈ r, Far i y) : Leg p x y k := by
  induction r using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton r j ih =>
    rw [← List.append_assoc,Reversal.leg_append] at h
    obtain ⟨z,a,b,ha,hb,he⟩ := h
    have hf := hr j (by simp)
    have h₁ := leg_step hb
    unfold Far at hf
    have h₂ : z = y ∧ b = 0 := by omega
    exact ih (leg_reduce (h₂.1 ▸ ha) (by omega)) (fun i hi => hr i (by simp [hi]))

private theorem path_empty {w : List Move} (hw : Path r z w) (hz : z ∉ r) : w = [] := by
  induction hw with
  | nil => rfl
  | skip _ _ ih => exact ih (fun h => hz (List.mem_cons_of_mem _ h))
  | act _ _ => exact (hz List.mem_cons_self).elim

theorem leg_cons_before (h : Leg (j::r) x y k)
    (hr : ∀ i ∈ r, Far i j) : Leg (r ++ [j]) x y k := by
  change Leg ([j] ++ r) x y k at h
  rw [Reversal.leg_append] at h
  obtain ⟨z,a,b,ha,hb,he⟩ := h
  rcases leg_step ha with ⟨rfl,rfl⟩ | ⟨rfl,h₁⟩
  · exact (leg_reduce hb (by omega)).mono (List.sublist_append_left _ _)
  · have hz : z ∉ r := fun h => by have := hr z h; unfold Far at this; omega
    have h₃ : z = y ∧ b = 0 := by
      obtain ⟨w,hw,e,h⟩ := hb
      have hw' := path_empty hw hz
      simp only [hw',endpoint,score] at e h
      omega
    exact (leg_reduce (h₃.1 ▸ ha) (by omega)).mono (List.sublist_append_right _ _)

theorem leg_cons_commute (j : ℤ) (hr : ∀ i ∈ r, Far i j) :
    Leg (j::r) = Leg (r ++ [j]) := by
  funext x y k
  apply propext
  refine ⟨fun h => leg_cons_before h hr,?_⟩
  rw [Reversal.leg_append]
  rintro ⟨z,a,b,ha,hb,he⟩
  rcases leg_step hb with ⟨rfl,rfl⟩ | ⟨rfl,_⟩
  · exact (leg_reduce ha (by omega)).mono (List.sublist_cons_of_sublist _ (List.Sublist.refl _))
  have hh := leg_ignore_right (p := []) (by simpa using ha : Leg ([] ++ r) x z a) hr
  obtain ⟨w,hw,e,h⟩ := hh
  cases hw
  simp only [endpoint,score] at e h
  subst x
  exact (leg_reduce hb (by omega)).mono (List.Sublist.cons_cons _ (List.nil_sublist _))

theorem leg_cons_splice (j : ℤ) (hr : ∀ i ∈ r, Far i j) (s : History) :
    Leg (j::(r ++ s)) = Leg (r ++ j::s) := by
  have h := congrArg (fun t => Reversal.mul t (Leg s)) (leg_cons_commute j hr)
  simpa only [← Reversal.leg_append,List.cons_append,List.append_assoc,List.nil_append] using h

theorem best_leg (h : Leg p = Leg q) (x : ℤ) : best p x = best q x := by
  obtain ⟨y,hy⟩ := leg_best p x
  obtain ⟨z,hz⟩ := leg_best q x
  exact le_antisymm (leg_bound (h ▸ hy : Leg q x y (best p x)))
    (leg_bound (h.symm ▸ hz : Leg p x z (best q x)))

theorem mem_restrict : x ∈ restrict B r ↔ x ∈ r ∧ x ∈ B := by simp [restrict]

structure Split (B R : Box) (r : History) : Prop where
  inside : ∀ j ∈ r, j ∈ R
  far : ∀ j ∈ r, j ∉ B → ∀ i ∈ B, Far j i

theorem Split.part (h : Split B R r) (hs : s.Sublist r) : Split B R s :=
  ⟨fun j hj => h.inside j (hs.subset hj),fun j hj => h.far j (hs.subset hj)⟩

theorem Split.front (h : Split B R r) :
    Leg r = Leg (restrict B r ++ restrict (R \ B) r) := by
  induction r with
  | nil => rfl
  | cons j r ih =>
    have hr := h.part (List.sublist_cons_of_sublist j (List.Sublist.refl r))
    have he : Leg (j::r) = Leg (j::(restrict B r ++ restrict (R \ B) r)) := by
      change Leg ([j] ++ r) = Leg ([j] ++ (restrict B r ++ restrict (R \ B) r))
      rw [Reversal.leg_append,Reversal.leg_append [j],ih hr]
    rw [he,restrict_cons,restrict_cons]
    have hj := h.inside j List.mem_cons_self
    by_cases hi : j ∈ B
    · simp [hi]
    simp only [hi,hj,Finset.mem_sdiff,not_false_eq_true,and_self,↓reduceIte]
    exact leg_cons_splice j (fun _ hx => (h.far _ List.mem_cons_self hi _ (mem_restrict.mp hx).2).symm) _

theorem leg_commute (h : ∀ i ∈ p, ∀ j ∈ q, Far j i) : Leg (p ++ q) = Leg (q ++ p) := by
  induction p with
  | nil => simp
  | cons i p ih =>
    apply Eq.trans _ (leg_cons_splice i (r := q) (h i List.mem_cons_self) p)
    change Leg ([i] ++ (p ++ q)) = Leg ([i] ++ (q ++ p))
    rw [Reversal.leg_append,Reversal.leg_append [i],ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi))]

theorem Split.back (h : Split B R r) :
    Leg r = Leg (restrict (R \ B) r ++ restrict B r) := by
  refine h.front.trans (leg_commute ?_)
  intro i hi j hj
  obtain ⟨hm,hj⟩ := mem_restrict.mp hj
  exact h.far _ hm (Finset.mem_sdiff.mp hj).2 _ (mem_restrict.mp hi).2

theorem Split.arrive (h : Split B R r) (hy : y ∈ B) :
    Leg (p ++ r) x y k ↔ Leg (p ++ restrict B r) x y k := by
  refine ⟨fun hl => ?_,fun hl => hl.mono ((restrict_sublist B r).append_left _)⟩
  rw [Reversal.leg_append,h.front,← Reversal.leg_append,← List.append_assoc] at hl
  refine leg_ignore_right hl ?_
  intro j hj
  obtain ⟨hm,hj⟩ := mem_restrict.mp hj
  exact h.far _ hm (Finset.mem_sdiff.mp hj).2 _ hy

theorem Split.future (h : Split B R r) (hy : y ∈ B) (q : History) :
    best (r ++ q) y = best (restrict B r ++ q) y := by
  refine Eq.trans (best_leg ?_ y) (best_skip (p := restrict (R \ B) r) ?_ _)
  · rw [← List.append_assoc,Reversal.leg_append,Reversal.leg_append _ q,h.back]
  exact fun e => (Finset.mem_sdiff.mp (mem_restrict.mp e).2).2 hy

theorem Split.whole (h : Split B R r) (g : Split B R s) (hB : restrict B r = restrict B s)
    (hC : restrict (R \ B) r = restrict (R \ B) s) (p q : History) (z : ℤ) :
    best (p ++ (r ++ q)) z = best (p ++ (s ++ q)) z := by
  apply best_leg
  simp only [Reversal.leg_append,h.front,g.front,hB,hC]

end
end KPZ.Delay
