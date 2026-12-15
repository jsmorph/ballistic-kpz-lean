module

public import KPZ.HeightMoments.Cuts

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Set

variable {t : ℝ≥0} {a b u v r : ℝ} {f g : ℝ → ℝ}

def portions (S : Set ℝ) (f : ℝ → ℝ) : Set ℝ :=
  {w | ∃ a ∈ S, ∃ b ∈ S, a ≤ b ∧ w = speed*(b-a) - (f b-f a)}

def boundaryCosts (t : ℝ≥0) (f : ℝ → ℝ) : Set ℝ :=
  {w | ∃ a b x y : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ t ∧ Boundary t f a x ∧ Boundary t f b y ∧
    x ≤ y ∧ w = speed*(b-a) - (y-x)}

def Under (t : ℝ≥0) (f : ℝ → ℝ) (r : ℝ) :=
  ∀ a ∈ cuts t, ∀ b ∈ cuts t, a ≤ b → speed*(b-a) - (f b-f a) ≤ r

theorem under_iff : Under t f r ↔ r ∈ upperBounds (portions (cuts t) f) := by
  constructor
  · rintro h _ ⟨a,ha,b,hb,hab,rfl⟩
    exact h a ha b hb hab
  exact fun h a ha b hb hab => h ⟨a,ha,b,hb,hab,rfl⟩

theorem Under.nonneg (h : Under t f r) : 0 ≤ r := by
  simpa using h 0 (cut_zero _) 0 (cut_zero _) le_rfl

theorem Under.boundaries (h : Under t f r) : r ∈ upperBounds (boundaryCosts t f) := by
  rintro _ ⟨a,b,x,y,ha,hab,hb,hx,hy,hxy,rfl⟩
  rcases hab.eq_or_lt with rfl|hab
  · rw [sub_self,mul_zero]
    linarith only [h.nonneg,hxy]
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε/(2*speed)
  have hd : 0 < δ := div_pos hε (by have := speed_pos;positivity)
  obtain ⟨p,hp,hpa,hp'⟩ := cut_between ha (lt_min hab (lt_add_of_pos_right _ hd))
    ((min_le_left _ _).trans hb)
  obtain ⟨hpb,hpd⟩ := lt_min_iff.mp hp'
  obtain ⟨q,hq,hq',hqb⟩ := cut_between (ha.trans (hpa.le.trans (le_max_left _ _)))
    (max_lt hpb (sub_lt_self _ hd)) hb
  obtain ⟨hpq,hqd⟩ := max_lt_iff.mp hq'
  have he : 2*speed*δ = ε := mul_div_cancel₀ _ (by have := speed_pos;positivity)
  linarith only [h p hp q hq hpq.le,hx.2 p hp hpa,hy.1 q hq hqb,he,
    mul_lt_mul_of_pos_left hpd speed_pos,mul_lt_mul_of_pos_left hqd speed_pos]

theorem Extension.inclusions (h : Extension t f g) :
    portions (cuts t) f ⊆ portions (Icc 0 (t:ℝ)) g ∧
    portions (Icc 0 (t:ℝ)) g ⊆ boundaryCosts t f := by
  constructor
  · rintro _ ⟨a,ha,b,hb,hab,rfl⟩
    exact ⟨a,cuts_sub _ ha,b,cuts_sub _ hb,hab,by rw [h.2 ha,h.2 hb]⟩
  rintro _ ⟨a,ha,b,hb,hab,rfl⟩
  exact ⟨a,b,g a,g b,ha.1,hab,hb.2,h.boundary ha,h.boundary hb,h.1 ha hb hab,rfl⟩

theorem Extension.under (h : Extension t f g) :
    Under t f r ↔ r ∈ upperBounds (portions (Icc 0 (t:ℝ)) g) := by
  exact ⟨fun hr _ hw => hr.boundaries (h.inclusions.2 hw),
    fun hr => under_iff.mpr (fun _ hw => hr (h.inclusions.1 hw))⟩

theorem portions_bounded (hf : MonotoneOn f (cuts t)) :
    Under t f (speed*t) := by
  intro a ha b hb hab
  have h := sub_nonneg.mpr (hf ha hb hab)
  have h₁ := (cuts_sub _ ha).1
  have h₂ := (cuts_sub _ hb).2
  exact (sub_le_self _ h).trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ h₁).trans h₂) speed_pos.le)

/-- For a finite path, the rational cuts already give the supremum over
real cuts and over all one-sided boundary values. -/
theorem Extension.suprema (h : Extension t f g) :
    sSup (portions (cuts t) f) = sSup (portions (Icc 0 (t:ℝ)) g) ∧
    sSup (portions (cuts t) f) = sSup (boundaryCosts t f) := by
  have hf : MonotoneOn f (cuts t) := fun a ha b hb hab =>
    (h.2 ha).ge.trans ((h.1 (cuts_sub _ ha) (cuts_sub _ hb) hab).trans_eq (h.2 hb))
  have hn : (portions (cuts t) f).Nonempty := ⟨_,0,cut_zero _,0,cut_zero _,le_rfl,rfl⟩
  have hb := (portions_bounded hf).boundaries
  have hu := (under_iff.mp (portions_bounded hf))
  have hr := under_iff.mpr (isLUB_csSup hn ⟨_,hu⟩).1
  have h₁ := csSup_le_csSup (show BddAbove (boundaryCosts t f) from ⟨_,hb⟩)
    (hn.mono h.inclusions.1) h.inclusions.2
  have h₂ := csSup_le_csSup (show BddAbove (portions (Icc 0 (t:ℝ)) g) from
    ⟨_,fun _ hw => hb (h.inclusions.2 hw)⟩) hn h.inclusions.1
  have h₃ := csSup_le ((hn.mono h.inclusions.1).mono h.inclusions.2)
    (fun _ hw => hr.boundaries hw)
  exact ⟨le_antisymm h₂ (h₁.trans h₃),le_antisymm (h₂.trans h₁) h₃⟩

end
end KPZ.HeightMoments
