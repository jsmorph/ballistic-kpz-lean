module

public import KPZ.Response.GeometryOptions

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Geometry

open Band

open Coarse

variable {S : Set ℝ} {y : Input} {c : Center} {N : ℝ≥0} {J : Prizes} {e : Experiment}
    {x z : ℤ} {L : ℝ}

theorem witness_at (h : Annulus.Sampled S y) (ha : -c.2 ∈ S) (h₀ : 0 ∈ S)
    (hb : (N:ℝ)-c.2 ∈ S) (hs : 0 ≤ c.2) (ht : c.2 ≤ N) (hx : x-c.1 = z)
    (hr : J.arrive x (cuts N (c,y)).1 ≠ ⊥)
    (hd : J.free (KPZ.join (cuts N (c,y))) - J.prefixScore x (cuts N (c,y)) -
      flatLevel x (cuts N (c,y)).2 ≤ L) :
    ∃ W : Witness J N c y L z,
      J.arrive x (cuts N (c,y)).1 = ↑((score W.front:ℝ)+J.reward W.index) := by
  have he := Prizes.arrive_coe (p := cuts N (c,y)) hr
  obtain ⟨i,hi,w,hw,hx',hw'⟩ := arrive_at (z := c.1) (x := x) h ha h₀ he
  obtain ⟨u,hu,hu'⟩ := flat_at h h₀ hb x c.1
  have hu'' : (score u:ℝ) = flatLevel x (cuts N (c,y)).2 := hu'
  rw [hx] at hx' hu
  have hv : Near J N c y L i (w++u) := by
    refine ⟨hi,h.concat ha h₀ hb (neg_nonpos.mpr hs) (sub_nonneg.mpr ht) hw
      (by rwa [source,hx']),?_⟩
    rw [value,total,earned,score_append,Nat.cast_add]
    linarith only [hw',hu'',hd]
  exact ⟨⟨i,w,u,hw,hu,hx',hv⟩,he.trans (congrArg _ hw'.symm)⟩

theorem witnesses (h : Annulus.Sampled S y) (ha : -c.2 ∈ S) (h₀ : 0 ∈ S)
    (hb : (N:ℝ)-c.2 ∈ S) (hs : 0 ≤ c.2) (ht : c.2 ≤ N)
    (hn : e.Near c.1 (cuts N (c,y)) L) :
    Witnesses e N c y L := by
  obtain ⟨⟨b,hb'⟩,h₁,h₂⟩ := hn
  obtain ⟨A,hA⟩ := witness_at h ha h₀ hb hs ht (sub_self c.1) hb'.left h₁
  obtain ⟨B,hB⟩ := witness_at h ha h₀ hb hs ht (by omega : c.1+1-c.1 = 1) hb'.right h₂
  refine ⟨A,B,?_⟩
  by_contra hh
  obtain ⟨f,g,hf,hg,hx,hz,hfg⟩ := swap_segments (h.reg.consistent _ _) hh
  have h₃ := le_arrive (x := c.1+1) (z := c.1) h ha h₀ A.near.1 hf
    (hx.trans (B.finish.trans (by omega)))
  have h₄ := le_arrive (x := c.1) (z := c.1) h ha h₀ B.near.1 hg
    (hz.trans (A.finish.trans (by omega)))
  have h₅ := lt_of_le_of_lt h₃ hb'.2
  have h₆ := lt_of_le_of_lt (add_le_add_left h₄ (↑b : WithBot ℝ)) hb'.1
  simp only [Experiment.offer,hA,hB,← WithBot.coe_add,WithBot.coe_lt_coe] at h₅ h₆
  have he : (score f:ℝ)+score g = score A.front + score B.front := by exact_mod_cast hfg
  linarith only [h₅,h₆,he]

end Geometry

end Coordinates

end Response

end
end KPZ
