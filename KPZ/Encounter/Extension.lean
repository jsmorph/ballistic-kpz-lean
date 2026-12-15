module

public import KPZ.Encounter.Basic
public import KPZ.Matching.Connection

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry Matching

namespace OriginalPath

variable {N : ℝ≥0} {T : Scale} {A : World N} {L a b g l : ℝ}
  {i j x : ℤ} {p : List Move} {m : Bool}

structure Setup (T : Scale) (A : World N) (L : ℝ) : Prop where
  sampled : A.At T.S A.y
  room : A.Room T.r
  fine : T.Fine
  slack : 5*L ≤ T.τ*T.Z
  localRows : RegularOn T A.y
  witness : ∀ m, Nonempty (Witness (A.J m) N A.c A.y L (site m))
  maximal : ∀ m, Maximal (A.J m) N A.c A.y L
  global : ∀ m, Global T.S A.y A.c N T.r T.τ T.μ (A.J m)
  close : ∀ m, Close (A.J m) A.c.1 (Coordinates.cuts N (A.c,A.y)) L (T.τ*T.W)

namespace Setup

variable (h : Setup T A L)

include h

theorem bounded {u : ℤ} {w : List Move} (hnear : Near (A.J m) N A.c A.y T.Z u w)
    (hv : Visits T.S A.y A.c T.r (A.beginSite m u) w) (hs : Span T.S T.r a b)
    (hp : Coarse.Part A.y A.first a b A.last (A.beginSite m u) w i p) :
    Boxed T.r T.M i p := by
  obtain ⟨j,f,hf,hr⟩ := (h.global m).range hnear hv
  exact boxed_part (part_sub h.sampled.toSound (horizons_start _ _ _)
    (horizons_stop _ _ _) (horizons_subset _ _ _ T.m8) (horizons_subset _ _ _ T.p8)
    (horizons_subset _ _ _ hs.left) (horizons_subset _ _ _ hs.right) h.room.left
    (by linarith only [T.real_pos,hs.low]) hs.order (by linarith only [T.real_pos,hs.high])
    h.room.right hf hp) hr

/-- Perturb both halves of the witness to go through a nearby site at time zero. -/
theorem through (m : Bool) (hx : NearZero T.r T.τ x) :
    ∃ g l, A.Front m A.y 0 x g ∧ A.Back A.y 0 x l ∧ -3*T.z*T.Z ≤ g+l := by
  obtain ⟨V⟩ := h.witness m
  have hτ : T.τ ≤ T.z := T.τ_t.trans T.t_z
  have hL : L ≤ T.τ*T.Z := by linarith only [h.slack,mul_pos T.tiny T.Z_pos]
  have hnear : Near (A.J m) N A.c A.y T.Z V.index (V.front++V.back) :=
    ⟨V.near.1,V.near.2.1,V.near.2.2.trans (add_le_add le_rfl
      (hL.trans (mul_le_of_le_one_left T.Z_pos.le T.τ_one)))⟩
  have hv : Visits T.S A.y A.c T.r (A.beginSite m V.index) (V.front++V.back) :=
    ⟨0,T.zero,by rw [abs_zero]; positivity,_,⟨_,_,rfl,V.first,V.finish⟩,Seed.site_near m⟩
  have hs : A.first ≤ -(T.r:ℝ) := by linarith only [h.room.left,T.real_pos]
  have ht : (T.r:ℝ) ≤ A.last := by linarith only [h.room.right,T.real_pos]
  obtain ⟨w,f,hf,hw,hf'⟩ := h.sampled.split (horizons_start _ _ _)
    (horizons_subset _ _ _ T.zero) (horizons_subset _ _ _ T.m1) hs
    (by linarith only [T.real_pos]) V.first
  obtain ⟨q,v,hq,hq',hv'⟩ := h.sampled.split (horizons_subset _ _ _ T.zero)
    (horizons_stop _ _ _) (horizons_subset _ _ _ T.p1) T.real_pos.le ht V.last
  let y := endpoint (A.beginSite m V.index) w
  have he : endpoint y f = site m := by
    unfold y
    rw [← endpoint_append,← hf]
    exact V.finish
  have ha : Span T.S T.r (-(T.r:ℝ)) 0 := ⟨T.m1,T.zero,by linarith only [T.real_pos],
    by linarith only [T.real_pos],by linarith only [T.real_pos]⟩
  have hb : Span T.S T.r 0 T.r := ⟨T.zero,T.p1,by linarith only [T.real_pos],
    T.real_pos.le,by linarith only [T.real_pos]⟩
  have hi := (h.bounded hnear hv ha (i := y) (p := f) ⟨w,V.back,by rw [hf],hw,rfl,hf',
    by rw [he]; exact V.last⟩).start.mono T.pos (T.M_B.trans T.B_Q)
  have hj := (h.bounded hnear hv hb (i := site m) (p := q)
    ⟨V.front,v,by rw [hq,List.append_assoc],V.first,V.finish,hq',hv'⟩).finish.mono
      T.pos (T.M_B.trans T.B_Q)
  have hr := h.fine.prescribed (hx.mono T.pos (by linarith only [T.τ_t,T.close,T.t_pos]))
  have hh := mul_pos T.δ_pos T.real_pos
  have hk := mul_pos T.δ_pos T.W_pos
  have hsite := (Seed.site_near (T := T) m).mono T.pos T.Q_one
  obtain ⟨u,hu,hu'⟩ := bounded_of_connect (h.localRows.perturb T.Q_one T.Q_le hτ T.z_one
    ha ha (by linarith only [T.real_pos]) (by linarith only [T.real_pos])
    (by rw [sub_self,abs_zero]; exact hh.le) (by rw [sub_self,abs_zero]; exact hh.le)
    hi hsite hi hr.near (by rw [sub_self,abs_zero]; exact hk.le) (hr.shift m) hf' he)
  obtain ⟨t,hu₁,hu₂⟩ := bounded_of_connect (h.localRows.perturb T.Q_one T.Q_le hτ T.z_one
    hb hb (by linarith only [T.real_pos]) (by linarith only [T.real_pos])
    (by rw [sub_self,abs_zero]; exact hh.le) (by rw [sub_self,abs_zero]; exact hh.le)
    hsite hj hr.near hj (hr.shift m) (by rw [sub_self,abs_zero]; exact hk.le) hq' rfl)
  have h₁ : A.Front m A.y (-(T.r:ℝ)) y
      ((A.J m).reward V.index + earned A.first (-(T.r:ℝ)) w - A.level m + A.ref) :=
    ⟨V.index,V.near.1,w,hw,rfl,rfl⟩
  have h₂ : A.Back A.y T.r (endpoint (site m) q) (earned T.r A.last v - A.ref) :=
    ⟨v,hv',rfl⟩
  refine ⟨_,_,h₁.extend hu.leg h.sampled T.m1 T.zero hs ha.order,
    h₂.extend hu₁.leg h.sampled T.zero T.p1 T.real_pos.le ht,?_⟩
  have h₃ := V.near.2.2
  rw [total,earned_append _ 0,hf,hq,earned_append _ (-(T.r:ℝ)),earned_append 0 T.r] at h₃
  unfold World.level World.first World.last
  linarith only [h₃,hu',hu₂,hL,mul_le_mul_of_nonneg_right hτ T.Z_pos.le]

end Setup

end OriginalPath

end
end KPZ.Encounter
