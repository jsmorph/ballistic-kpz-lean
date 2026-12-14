module

public import KPZ.Panels.Clip
public import KPZ.Panels.Paths

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

def moment (c : Setup) (t : ℤ) := c.row (.site t 0)

def pointAt (X : ℤ → ℤ) (t : ℤ) := Vertex.site t (X t)

def Touch (c : Setup) (P : ℕ) (ω : Inputs) (X : ℤ → ℤ) (a : Marked) :=
  Contact c P ω a ∧ Through X a.point

def dividerAt (c : Setup) (P : ℕ) (z : Point) (ω : Inputs) (s : Bool) :=
  (c.track s (c.selected s z P ω)).site ω

variable {c : Setup} {X Y : ℤ → ℤ} {l t u : ℤ} {J P : ℕ} {z : Point} {ω : Inputs}

theorem row_point (c : Setup) (X : ℤ → ℤ) (t : ℤ) :
    c.row (pointAt X t) = moment c t := rfl

theorem col_point (c : Setup) (X : ℤ → ℤ) (t : ℤ) :
    c.column (pointAt X t) = X t / c.f.drift := rfl

theorem moment_period (c : Setup) (j : ℤ) : moment c (j*c.f.layers) = j :=
  c.row_site _ _

theorem moment_layer (c : Setup) (i : ℕ) : moment c (layer c i) = i :=
  moment_period _ _

theorem moment_mono (c : Setup) : Monotone (moment c) :=
  fun _ _ h => c.row_mono (by simp only [Vertex.height]; omega)

theorem moment_lt (h : moment c l < moment c u) : l < u :=
  lt_of_not_ge fun h' => h.not_ge (moment_mono c h')

theorem row_moment (c : Setup) (v : Vertex) : c.row v = moment c (before v) :=
  row_before c rfl

theorem height_point (X : ℤ → ℤ) (t : ℤ) :
    (pointAt X t).height = 2*t := rfl

theorem meet_through (c : Setup) (ω : Inputs) (hX : steps X) (hY : steps Y)
    (ht : l ≤ u) (ha : X l ≤ Y l) (hb : Y u ≤ X u) :
    ∃ v, Through X v ∧ Through Y v ∧ 2*l ≤ v.height ∧ v.height ≤ 2*u := by
  obtain ⟨_,_,hx,_,hp⟩ := Along.full c.Λ ω.1 X hX l (u-l).toNat
  obtain ⟨_,_,hy,_,hq⟩ := Along.full c.Λ ω.1 Y hY l (u-l).toNat
  obtain ⟨v,hv,hv'⟩ := hx.intersect hy ha (by rw [show l+↑(u-l).toNat = u by omega]; exact hb)
  have hm := walk_between hx v hv
  rw [show l+↑(u-l).toNat = u by omega] at hm
  exact ⟨v,hp v hv,hq v hv',hm⟩

theorem divider_column (c : Setup) (P : ℕ) (z : Point) (ω : Inputs) (s : Bool) (t : ℤ) :
    |dividerAt c P z ω s t / c.f.drift -
      (Junction.advance s z (moment c t-z.1)).2| ≤ 15504 := by
  have hu : c.On s (c.selected s z P ω) ω (pointAt (dividerAt c P z ω s) t) := rfl
  have hx := c.on_column hu
  rw [row_point,col_point,c.selected_time] at hx
  have hv := c.selected_space s z P ω
  cases s <;> simp only [Junction.advance,Junction.orient,mirror,Bool.false_eq_true,ite_false,
    ite_true,Prod.snd_add,abs_le] at hx hv ⊢ <;> omega

theorem cross_boundary (hs : Spacing J P) (z : Point) (ω : Inputs)
    (hX : steps X) (hl : moment c l = z.1-J) (hu : moment c u = z.1+J)
    (hk : X l / c.f.drift = z.2 ∨ X u / c.f.drift = z.2) :
    ∃ s v, Through X v ∧ c.On s (c.selected s z P ω) ω v ∧
      2*l ≤ v.height ∧ v.height ≤ 2*u := by
  have := hs.large
  have ht := (moment_lt (c := c) (l := l) (u := u) (by omega)).le
  have h₁ := divider_column c P z ω false l
  have h₂ := divider_column c P z ω true l
  have h₃ := divider_column c P z ω false u
  have h₄ := divider_column c P z ω true u
  simp only [Junction.advance,Junction.orient,mirror,Bool.false_eq_true,ite_false,
    ite_true,Prod.snd_add,abs_le] at h₁ h₂ h₃ h₄
  have hdiv (a b : ℤ) (h : a/c.f.drift < b/c.f.drift) : a ≤ b :=
    le_of_not_gt fun h' => h.not_ge (Int.ediv_le_ediv c.drift h'.le)
  have hY (s : Bool) : steps (dividerAt c P z ω s) := (c.track s _).steps ω
  rcases (show z.2 ≤ X l / c.f.drift ∧ X u / c.f.drift ≤ z.2 ∨
      X l / c.f.drift ≤ z.2 ∧ z.2 ≤ X u / c.f.drift by omega) with h|h
  · obtain ⟨v,hy,hx,hv⟩ := meet_through c ω (hY false) hX ht
      (hdiv _ _ (by omega)) (hdiv _ _ (by omega))
    exact ⟨false,v,hx,hy,hv⟩
  · obtain ⟨v,hx,hy,hv⟩ := meet_through c ω hX (hY true) ht
      (hdiv _ _ (by omega)) (hdiv _ _ (by omega))
    exact ⟨true,v,hx,hy,hv⟩

theorem contact_interval (hs : Spacing J P) (z : Point) (ω : Inputs)
    (hX : steps X) (hl : moment c l = z.1-J) (hu : moment c u = z.1+J)
    (hk : X l / c.f.drift = z.2 ∨ X u / c.f.drift = z.2) :
    ∃ a, Touch c P ω X a ∧ 2*l ≤ a.point.height ∧ a.point.height ≤ 2*u ∧
      |c.row a.point-z.1| ≤ (J:ℤ) ∧ |c.column a.point-z.2| ≤ 2*(J:ℤ) := by
  obtain ⟨s,v,hx,ho,ha,hb⟩ := cross_boundary hs z ω hX hl hu hk
  have h₁ : moment c l ≤ c.row v := c.row_mono ha
  have h₂ : c.row v ≤ moment c u := c.row_mono hb
  have hr : |c.row v-z.1| ≤ (J:ℤ) := by rw [abs_le]; omega
  have hd := c.on_distance ho
  rw [c.selected_time] at hd
  have := hs.large
  have := hs.wide
  have hv : c.Available P z ω (c.cut P z s v ω) :=
    .inr ⟨s,ho,show 3*|c.row v-z.1| ≤ (P:ℤ) by omega,rfl⟩
  refine ⟨_,⟨⟨_,hv⟩,hx⟩,ha,hb,hr,?_⟩
  change |c.column v-z.2| ≤ 2*(J:ℤ)
  have h₃ := abs_le.mp hd
  have h₄ := abs_le.mp (c.selected_space s z P ω)
  rw [abs_le]
  omega

theorem future (hs : Spacing J P) (ω : Inputs) (hX : steps X) (c : Setup) (t : ℤ) :
    ∃ a, Touch c P ω X a ∧ 2*t ≤ a.point.height ∧ c.row a.point ≤ moment c t+2*J ∧
      |c.column a.point-X t/c.f.drift| ≤ 2*(J:ℤ) := by
  let z : Point := (moment c t+J,X t/c.f.drift)
  let u := (moment c t+2*J)*(c.f.layers:ℤ)
  obtain ⟨a,ha,ht,_,hr,hx⟩ := contact_interval hs z ω hX (l := t) (u := u)
    (by unfold z; simp) (by unfold u z; rw [moment_period]; dsimp; omega) (.inl rfl)
  simp only [z,abs_le] at hr
  exact ⟨a,ha,ht,by omega,hx⟩

theorem past (hs : Spacing J P) (ω : Inputs) (hX : steps X) (c : Setup) (t : ℤ) :
    ∃ a, Touch c P ω X a ∧ a.point.height ≤ 2*t ∧ moment c t-2*J ≤ c.row a.point ∧
      |c.column a.point-X t/c.f.drift| ≤ 2*(J:ℤ) := by
  let z : Point := (moment c t-J,X t/c.f.drift)
  let l := (moment c t-2*J)*(c.f.layers:ℤ)
  obtain ⟨a,ha,_,ht,hr,hx⟩ := contact_interval hs z ω hX (l := l) (u := t)
    (by unfold l z; rw [moment_period]; dsimp; omega) (by unfold z; simp) (.inr rfl)
  simp only [z,abs_le] at hr
  exact ⟨a,ha,ht,by omega,hx⟩

end
end KPZ.Panels
