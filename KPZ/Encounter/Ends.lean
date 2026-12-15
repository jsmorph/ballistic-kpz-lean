module

public import KPZ.Encounter.Extension
public import KPZ.Matching.Budget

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

namespace Setup

variable (h : Setup T A L)

include h

theorem close_option {k : ℕ} (hp : A.Front m A.y 0 i g) (hq : A.Back A.y 0 j l)
    (he : Allowed 0 i j k) (hs : -5*L ≤ g+k+l) :
    NearZero T.r T.τ i ∧ NearZero T.r T.τ j := by
  let p := Coordinates.cuts N (A.c,A.y)
  obtain ⟨u,hu,f,hf,hi,rfl⟩ := hp
  obtain ⟨v,hv,rfl⟩ := hq
  have h₁ : ↑((score f:ℝ)+(A.J m).reward u) ≤ (A.J m).arrive (i+A.c.1) p.1 :=
    le_arrive (z := A.c.1) h.sampled (horizons_start _ _ _) (horizons_subset _ _ _ T.zero)
      hu hf (by rw [add_sub_cancel_right]; exact hi)
  have h₂ : (score v:ℝ) ≤ flatLevel (j+A.c.1) p.2 :=
    le_flat (z := A.c.1) h.sampled (horizons_subset _ _ _ T.zero) (horizons_stop _ _ _)
      (by rw [add_sub_cancel_right]; exact hv)
  have hk : Allowed A.c.1 (i+A.c.1) (j+A.c.1) k := by simpa only [zero_add] using he.translate A.c.1
  have h₃ : ↑((A.J m).free (KPZ.join p)-5*L) ≤
      (A.J m).optionScore (i+A.c.1) (j+A.c.1) k p := by
    refine le_trans ?_ (add_le_add_left h₁ (↑((k:ℝ)+flatLevel (j+A.c.1) p.2) : WithBot ℝ))
    rw [← WithBot.coe_add,WithBot.coe_le_coe]
    unfold World.level Geometry.value World.first World.last earned at hs
    unfold p at *
    linarith only [hs,h₂]
  have hh := h.close m _ _ _ hk h₃
  simpa [NearZero] using hh

theorem complete {k : ℕ} (hp : A.Front m A.y 0 i g) (hq : A.Back A.y 0 j l)
    (he : Allowed 0 i j k) (hs : -5*L ≤ g+k+l) :
    NearZero T.r T.τ i ∧ NearZero T.r T.τ j ∧
    (∃ u, A.Back A.y 0 i u ∧ -T.Z ≤ g+u) ∧
    (∃ v, A.Front m A.y 0 j v ∧ -T.Z ≤ v+l) := by
  obtain ⟨hi,hj⟩ := h.close_option hp hq he hs
  obtain ⟨_,_,h₁,h₂,h₃⟩ := h.through m hi
  obtain ⟨_,_,h₄,h₅,h₆⟩ := h.through m hj
  have hτ := mul_le_mul_of_nonneg_right (T.τ_t.trans T.t_z) T.Z_pos.le
  have hz := mul_le_mul_of_nonneg_right T.z_le T.Z_pos.le
  refine ⟨hi,hj,⟨_,h₂,?_⟩,_,h₄,?_⟩
  · linarith only [hs,h₃,h₁.option hq he (h.maximal m),h.slack,hτ,hz,T.Z_pos]
  · linarith only [hs,h₆,hp.option h₅ he (h.maximal m),h.slack,hτ,hz,T.Z_pos]

theorem short (hp : A.Front m A.y a x g) (hw : Segment (read A.y a b) x p)
    (hq : A.Back A.y b (endpoint x p) l) (hs : Span T.S T.r a b) (hb : b-a ≤ T.gate)
    (hg : -T.Z ≤ g+earned a b p+l)
    (hc : (a = 0 ∧ NearZero T.r T.τ x) ∨ (b = 0 ∧ NearZero T.r T.τ (endpoint x p))) :
    Boxed T.r T.D x p ∧ NearZero T.r T.w₀ x ∧ NearZero T.r T.w₀ (endpoint x p) := by
  obtain ⟨i,hi,w,hw,he,hh,h₁,h₂⟩ := hp.through hw hq h.sampled hs.left hs.right
    (by linarith only [h.room.left,hs.low,T.real_pos]) hs.order
    (by linarith only [h.room.right,hs.high,T.real_pos])
  have hn : Near (A.J m) N A.c A.y T.Z i w :=
    ⟨hi,hw,by change A.level m ≤ _; linarith only [he,hg]⟩
  have hv : Visits T.S A.y A.c T.r (A.beginSite m i) w := by
    rcases hc with ⟨rfl,hx⟩|⟨rfl,hx⟩
    · exact ⟨0,T.zero,by rw [abs_zero]; positivity,_,h₁,hx.mono T.pos T.τ_one⟩
    · exact ⟨0,T.zero,by rw [abs_zero]; positivity,_,h₂,hx.mono T.pos T.τ_one⟩
  have hm := (h.global m).motion T.τ_s T.s_one hn hv hs.left hs.right
    (by linarith only [hs.low,T.real_pos]) hs.order (by linarith only [hs.high,T.real_pos])
    (hb.trans (mul_le_mul_of_nonneg_right
      (by linarith only [h.fine.smooth,T.small,T.e_pos]) T.real_pos.le)) hh
  refine ⟨(h.bounded hn hv hs hh).mono T.pos T.M_D,?_⟩
  have hd := mul_le_mul_of_nonneg_right
    (show T.τ+T.s ≤ T.w₀ by linarith only [T.τ_s,T.short,T.close,T.s_pos]) T.W_pos.le
  rcases hc with ⟨_,hx⟩|⟨_,hx⟩ <;>
    unfold NearZero at hx ⊢ <;> rw [abs_le] at hx hm <;>
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [hx,hm,hd]

theorem confined_middle (M : Middle T A.y)
    (hp : A.Front m A.y (-T.gate) M.x g) (hq : A.Back A.y T.gate M.stop l)
    (hu : -5*L ≤ g+M.gain+l) :
    NearZero T.r T.w₀ M.x ∧ NearZero T.r T.w₀ M.stop ∧
      Boxed T.r T.D M.x M.p ∧ Boxed T.r T.D M.a M.q := by
  have ha : Span T.S T.r (-T.gate) 0 :=
    ⟨T.neg_height,T.zero,by linarith only [T.gate_le,T.real_pos],
      by linarith only [T.gate_pos'],by linarith only [T.real_pos]⟩
  have hb : Span T.S T.r 0 T.gate :=
    ⟨T.zero,T.height,by linarith only [T.real_pos],T.gate_pos'.le,
      by linarith only [T.gate_le,T.real_pos]⟩
  have h₁ := hp.extend (Matching.Leg.mk M.left) h.sampled ha.left T.zero
    (by linarith only [h.room.left,T.gate_le,T.real_pos]) ha.order
  have h₂ := hq.extend (Matching.Leg.mk M.right) h.sampled T.zero hb.right hb.order
    (by linarith only [h.room.right,T.gate_le,T.real_pos])
  obtain ⟨hi,hj,⟨_,hr,hr'⟩,_,hl,hl'⟩ := h.complete h₁ h₂ M.edge
    (by unfold Middle.gain at hu; linarith only [hu])
  have hp' := h.short hp M.left hr ha (by simp) hr' (.inr ⟨rfl,hi⟩)
  have hq' := h.short hl M.right hq hb (by simp) (by rw [add_assoc]; exact hl') (.inl ⟨rfl,hj⟩)
  exact ⟨hp'.2.1,hq'.2.2,hp'.1,hq'.1⟩

end Setup

end OriginalPath

end
end KPZ.Encounter
