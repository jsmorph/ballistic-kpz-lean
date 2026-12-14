module

public import KPZ.Junction.Tracks

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

def axis (z y : Point) := z.1-z.2+y.1+y.2

namespace Setup

variable (c : Setup) {z y : Point} {ω η : Inputs} {u : Vertex}

def Meets (z y : Point) (ω : Inputs) (u : Vertex) : Prop :=
  c.On false z ω u ∧ c.On true y ω u

theorem track_direction (s : Bool) (z : Point) (ω : Inputs) (j : ℤ) :
    |(c.track s z).site ω (j*c.f.layers) -
      (advance s z (j-z.1)).2 * c.f.drift| ≤ c.f.drift := by
  let a := c.base (advance s z (j-z.1))
  have h₁ : a.1 = j*c.f.layers := by
    simp only [a,base,advance,Prod.fst_add,orient_time]
    ring
  have h₂ : ((c.label s).route a).site ω = (c.track s z).site ω := by
    rw [show a = _ from c.base_advance _ _ _,Label.route_anchor]
    rfl
  have he := (c.label s).tracks a ω a.1
  rw [Frame.line,sub_self,mul_zero,zero_add,h₂,← Int.cast_sub,← Int.cast_abs] at he
  have h : |(c.track s z).site ω a.1 - a.2| ≤ c.f.drift := by exact_mod_cast he.trans c.scale.radius
  rw [h₁] at h
  exact h

theorem crossing_start (z y : Point) (ω : Inputs) {j : ℤ} (hj : 2*j+2 ≤ axis z y) :
    (c.track false z).site ω (j*c.f.layers) ≤ (c.track true y).site ω (j*c.f.layers) := by
  have hp := (abs_le.mp (c.track_direction false z ω j)).2
  have hq := (abs_le.mp (c.track_direction true y ω j)).1
  have hh : (advance false z (j-z.1)).2 + 2 ≤ (advance true y (j-y.1)).2 := by
    simp only [advance,orient,mirror,Bool.false_eq_true,ite_false,ite_true,Prod.snd_add]
    unfold axis at hj
    omega
  have he := mul_le_mul_of_nonneg_right hh c.drift.le
  rw [add_mul] at he
  omega

theorem crossing_end (z y : Point) (ω : Inputs) {j : ℤ} (hj : axis z y+2 ≤ 2*j) :
    (c.track true y).site ω (j*c.f.layers) ≤ (c.track false z).site ω (j*c.f.layers) := by
  have hp := (abs_le.mp (c.track_direction false z ω j)).1
  have hq := (abs_le.mp (c.track_direction true y ω j)).2
  have hh : (advance true y (j-y.1)).2 + 2 ≤ (advance false z (j-z.1)).2 := by
    simp only [advance,orient,mirror,Bool.false_eq_true,ite_false,ite_true,Prod.snd_add]
    unfold axis at hj
    omega
  have he := mul_le_mul_of_nonneg_right hh c.drift.le
  rw [add_mul] at he
  omega

theorem crossing_exists (z y : Point) (ω : Inputs) : ∃ u, c.Meets z y ω u := by
  let j := axis z y/2 - 2
  let i := j*(c.f.layers:ℤ)
  let n := 4*c.f.layers
  obtain ⟨_,_,h₁,_,hu⟩ := Along.full c.Λ ω.1 _ ((c.track false z).steps ω) i n
  obtain ⟨_,_,h₂,_,hv⟩ := Along.full c.Λ ω.1 _ ((c.track true y).steps ω) i n
  have ha : 2*j+2 ≤ axis z y := by unfold j; omega
  have hb : axis z y+2 ≤ 2*(j+4) := by unfold j; omega
  have he : i+n = (j+4)*(c.f.layers:ℤ) := by simp [i,n,add_mul]
  obtain ⟨u,hx,hy⟩ := h₁.intersect h₂ (c.crossing_start _ _ _ ha)
    (by rw [he]; exact c.crossing_end _ _ _ hb)
  exact ⟨u,hu u hx,hv u hy⟩

theorem crossing_row (hu : c.Meets z y ω u) : |2*c.row u - axis z y| ≤ 6 := by
  have h := (c.base_near.mp (meeting_near c.scale
    ((c.on_iff _ _ _ _).mp hu.1) ((c.on_iff _ _ _ _).mp hu.2)))
  rw [distance_bounds] at h
  have he := h.2
  simp only [advance,orient,mirror,Bool.false_eq_true,ite_false,ite_true,Prod.snd_add,
    Nat.cast_ofNat,abs_le] at he
  rw [axis,abs_le]
  omega

theorem crossing_translate (z y b : Point) (ω : Inputs) (u : Vertex) :
    c.Meets (z+b) (y+b) ω (u.shift (c.base b)) ↔ c.Meets z y (shift (c.base b) ω) u := by
  rw [Meets,Meets,c.on_translate,c.on_translate]

theorem crossing_reflect (z y : Point) (ω : Inputs) (u : Vertex) :
    c.Meets (mirror y) (mirror z) (flip ω) u.flip ↔ c.Meets z y ω u := by
  exact ((c.on_reflect true y ω u).and (c.on_reflect false z ω u)).trans and_comm

theorem crossing_first (z y : Point) (ω : Inputs) :
    ∃ u, c.Meets z y ω u ∧ ∀ v, c.Meets z y ω v → u.height ≤ v.height := by
  let F := fun t : ℤ => ∃ u, c.Meets z y ω u ∧ u.height = t
  have hF : ∃ t, F t := by
    obtain ⟨u,h⟩ := c.crossing_exists z y ω
    exact ⟨u.height,u,h,rfl⟩
  have hb : ∃ b, ∀ t, F t → b ≤ t := by
    refine ⟨(axis z y/2-4)*(2*(c.f.layers:ℤ)),?_⟩
    rintro t ⟨u,h,rfl⟩
    have he := (abs_le.mp (c.crossing_row h)).1
    exact (mul_le_mul_of_nonneg_right (by omega : axis z y/2-4 ≤ c.row u)
      c.denom_pos.le).trans (c.row_lower u)
  obtain ⟨_,⟨u,h,rfl⟩,hh⟩ := Int.exists_least_of_bdd hb hF
  exact ⟨u,h,fun v hv => hh _ ⟨v,hv,rfl⟩⟩

def meet (z y : Point) (ω : Inputs) := (c.crossing_first z y ω).choose

theorem meet_spec (z y : Point) (ω : Inputs) : c.Meets z y ω (c.meet z y ω) :=
  (c.crossing_first z y ω).choose_spec.1

theorem meet_le (hu : c.Meets z y ω u) : (c.meet z y ω).height ≤ u.height :=
  (c.crossing_first z y ω).choose_spec.2 u hu

theorem meet_eq (hu : c.Meets z y ω u) (he : ∀ v, c.Meets z y ω v → u.height ≤ v.height) :
    c.meet z y ω = u :=
  Through.unique (c.meet_spec _ _ _).1 hu.1 (le_antisymm (c.meet_le hu) (he _ (c.meet_spec _ _ _)))


theorem crossing_measurable (z y : Point) (u : Vertex) :
    Measurable (fun ω => c.Meets z y ω u) :=
  (c.on_measurable _ _ _).and (c.on_measurable _ _ _)

theorem meet_measurable (z y : Point) : Measurable (c.meet z y) := by
  apply measurable_to_countable
  intro ω
  let u := c.meet z y ω
  have he : c.meet z y ⁻¹' {u} = {η | c.Meets z y η u ∧
      ∀ v, c.Meets z y η v → u.height ≤ v.height} := by
    ext η
    change c.meet z y η = u ↔ _
    constructor
    · intro h
      rw [← h]
      exact ⟨c.meet_spec _ _ _,fun _ hv => c.meet_le hv⟩
    · exact fun h => c.meet_eq h.1 h.2
  rw [he,measurableSet_setOfPred]
  exact (c.crossing_measurable z y u).and
    (Measurable.forall fun v => (c.crossing_measurable z y v).imp measurable_const)

theorem meet_translate (z y b : Point) (ω : Inputs) :
    c.meet (z+b) (y+b) ω = (c.meet z y (shift (c.base b) ω)).shift (c.base b) := by
  refine c.meet_eq ((c.crossing_translate _ _ _ _ _).mpr (c.meet_spec _ _ _)) ?_
  intro v hv
  have h : c.Meets z y (shift (c.base b) ω) (v.shift (-c.base b)) := by
    rw [← c.crossing_translate,unshift]
    exact hv
  have ht := c.meet_le h
  rw [height_shift,Prod.fst_neg] at ht
  rw [height_shift]
  omega

theorem meet_reflect (z y : Point) (ω : Inputs) :
    c.meet (mirror y) (mirror z) (flip ω) = (c.meet z y ω).flip := by
  refine c.meet_eq ((c.crossing_reflect _ _ _ _).mpr (c.meet_spec _ _ _)) ?_
  intro v hv
  have h : c.Meets z y ω v.flip := by
    rw [← c.crossing_reflect,unflip]
    exact hv
  simpa only [height_flip] using c.meet_le h

theorem meet_congr (he : ∀ u, |2*c.row u - axis z y| ≤ 6 →
    (c.Meets z y ω u ↔ c.Meets z y η u)) : c.meet z y ω = c.meet z y η := by
  have h := c.meet_spec z y η
  refine c.meet_eq ((he _ (c.crossing_row h)).mpr h) ?_
  exact fun _ hv => c.meet_le ((he _ (c.crossing_row hv)).mp hv)

end Setup

end
end KPZ.Junction
