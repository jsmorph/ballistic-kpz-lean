module

public import KPZ.Matching.Witness

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open Response.Coordinates.Coarse

variable {N : ℝ≥0} {T : Scale} {A : World N} {m n : Bool} {a b g l : ℝ}
    {x i j : ℤ} {w p f : List Move} {P : Seed T A}

def Qualified (T : Scale) (A : World N) (m : Bool) (a b : ℝ) (x : ℤ) (p : List Move) :=
  ∃ i w, Near (A.J m) N A.c A.y (T.ξ*T.Z) i w ∧
    Restricted A.y A.c N T.r T.D (A.beginSite m i) w ∧
    Part A.y A.first a b A.last (A.beginSite m i) w x p

theorem Qualified.meet (h : Qualified T A m a b x p) (h' : Qualified T A m a b i f)
    (P : Seed T A) (hs : Span T.S T.r a b) (hl : (T.r:ℝ)/16 ≤ b-a) :
    ¬ Apart (read A.y a b) x p i f := by
  obtain ⟨_,_,h₁,h₂,h₃⟩ := h
  obtain ⟨_,_,h₄,h₅,h₆⟩ := h'
  exact (P.meeting m).meet h₁ h₄ h₂ h₅ hs.left hs.right hs.low hl hs.high h₃ h₆

theorem restricted_mono (hr : 0 < T.r)
    (h : Restricted A.y A.c N T.r T.M i w) : Restricted A.y A.c N T.r T.D i w := by
  obtain ⟨x,f,hf,hb⟩ := h
  exact ⟨x,f,hf,hb.mono hr T.M_D⟩

theorem visit_qualified (P : Seed T A) (h : A.Front m A.y a x g)
    (hp : Segment (read A.y a b) x p) (h' : A.Back A.y b (endpoint x p) l)
    (hs : Span T.S T.r a b) (hg : -T.ξ*T.Z ≤ g+earned a b p+l)
    (hv : (|a| ≤ (T.r:ℝ)/16 ∧ NearZero T.r 1 x) ∨
      (|b| ≤ (T.r:ℝ)/16 ∧ NearZero T.r 1 (endpoint x p))) :
    Qualified T A m a b x p := by
  obtain ⟨i,hi,w,hw,he,hh,h₁,h₂⟩ := h.through hp h' P.sampled hs.left hs.right
    (by linarith only [P.room.left,hs.low,T.real_pos]) hs.order
    (by linarith only [P.room.right,hs.high,T.real_pos])
  have hu : Near (A.J m) N A.c A.y (T.ξ*T.Z) i w :=
    ⟨hi,hw,by change A.level m ≤ _; linarith only [he,hg]⟩
  have hnear : Near (A.J m) N A.c A.y T.Z i w :=
    ⟨hi,hw,hu.2.2.trans (add_le_add le_rfl (mul_le_of_le_one_left T.Z_pos.le T.ξ_small))⟩
  refine ⟨i,w,hu,restricted_mono (A := A) T.pos ((P.global m).range hnear ?_),hh⟩
  rcases hv with h|h
  · exact ⟨a,hs.left,h.1,_,h₁,h.2⟩
  · exact ⟨b,hs.right,h.1,_,h₂,h.2⟩

namespace Seed

variable (P : Seed T A) (m : Bool)

theorem tight : Near (A.J m) N A.c A.y (T.ξ'*T.Z) (P.wit m).index (P.walk m) :=
  ⟨(P.wit m).near.1,(P.wit m).near.2.1,(P.wit m).near.2.2.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right T.τ_ξ T.Z_pos.le))⟩

theorem restricted : Restricted A.y A.c N T.r T.D (P.start m) (P.walk m) :=
  restricted_mono (A := A) T.pos ((P.global m).range (P.near m) (P.visit m))

theorem qualified (hf : Part A.y A.first a b A.last (P.start m) (P.walk m) x f) :
    Qualified T A m a b x f :=
  ⟨_,_,⟨(P.wit m).near.1,(P.wit m).near.2.1,(P.tight m).2.2.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right T.ξ_le T.Z_pos.le))⟩,
    P.restricted m,hf⟩

include P in
theorem center (hp : A.SafeFront m T.r T.D 0 x g) (hq : A.SafeBack T.r T.D 0 x l)
    (he : -T.ξ'*T.Z ≤ g+l) : |(x:ℝ)-site m| ≤ T.w₀/10*T.W := by
  obtain ⟨i,hi,w,hw,hu,hpos,hv⟩ :=
    hp.finish hq P.sampled P.room T.m8 T.zero T.p8
      (by linarith only [T.real_pos]) (by linarith only [T.real_pos])
  exact (P.meeting m).diameter ⟨hi,hw,by change A.level m ≤ _; linarith only [hu,he]⟩
    (P.tight m) hv (P.restricted m) hpos ⟨_,_,rfl,P.first m,P.finish m⟩

end Seed

namespace Inlet

theorem unique (I : Inlet P n a) (J : Inlet P m a)
    (h : Qualified T A m a 0 I.pos I.after) : m = n := by
  have hm := h.meet (P.qualified m J.part) P
    ⟨I.left,T.zero,by linarith only [I.low,T.real_pos],by linarith only [I.high,T.real_pos],
      by linarith only [T.real_pos]⟩ (by linarith only [I.high,T.real_pos])
  cases m <;> cases n
  · rfl
  · exact (hm (apart_symm (J.apart I))).elim
  · exact (hm (I.apart J)).elim
  · rfl

theorem between (I : Inlet P n a) (J : Inlet P n b) (hle : a ≤ b) :
    Leg A.y a b I.pos J.pos (I.gain-J.gain) := by
  obtain ⟨p,q,hp,h₁,h₂⟩ := P.sound.split I.left T.zero J.left hle
    (by linarith only [J.high,T.real_pos]) I.last
  have hf := P.sampled.concat (horizons_start _ _ _) (horizons_subset _ _ _ I.left)
    (horizons_subset _ _ _ J.left) (by linarith only [I.low,T.real_pos,P.room.left] :
      A.first ≤ a) hle I.first h₁
  have hh : I.before++p++q = J.before++J.after := by
    rw [List.append_assoc,← hp,← I.split,J.split]
  have he := matching_prefix hf J.first hh
  refine ⟨p,h₁,?_,?_⟩
  · rw [pos,pos,← endpoint_append,he.1]
  · rw [gain,gain,hp,he.2,earned_append _ b,add_sub_cancel_right]

end Inlet

end
end KPZ.Matching
