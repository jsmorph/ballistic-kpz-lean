module

public import KPZ.Response.GeometryMaximum
public import KPZ.Response.ActiveSites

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

open Truncation

variable {S : Set ℝ} {y : Input} {c : Center} {N n : ℝ≥0} {J : Prizes}
    {i x z : ℤ} {k : ℕ} {w : List Move} {D L : ℝ}

theorem option_step (h : Allowed 0 x z k) : x-2 ≤ z ∧ z ≤ x+2 ∧ k ≤ 1 := by
  obtain ⟨u,hu,hh⟩ := h
  rcases hh with h|⟨j,hj,h⟩
  · omega
  unfold Marks.Link at h
  omega

theorem option_bound (h : Annulus.Sampled S y) (ha : -c.2 ∈ S) (h₀ : 0 ∈ S)
    (hb : (N:ℝ)-c.2 ∈ S) (hn : 8 ≤ (n:ℝ)) (hz : c.1 ∈ sites n)
    (hJ : ∀ i ∈ J.indices, J.site i ∈ sources n)
    (hp : Marks.Marked (cuts N (c,y))) (he : cuts N (c,y) ∉ exception n c.1 D)
    (hi : i ∈ J.indices) (hw : Segment (read y (-c.2) 0) (source J c i) w)
    (hk : Allowed 0 (endpoint (source J c i) w) z k)
    {q : List Move} (hq : Segment (read y 0 (N-c.2)) z q) :
    J.reward i + earned (-c.2) 0 w + k + earned 0 (N-c.2) q ≤ value J N c y + (D+1) := by
  let x := endpoint (source J c i) w
  let p := cuts N (c,y)
  have hx : ↑((score w:ℝ)+J.reward i) ≤ J.arrive (x+c.1) p.1 :=
    le_arrive (z := c.1) h ha h₀ hi hw (add_sub_cancel_right x _).symm
  have hr : J.arrive (x+c.1) p.1 ≠ ⊥ :=
    (WithBot.bot_lt_coe _).trans_le hx |>.ne'
  have hs : x+c.1 ∈ sites n := by
    have hh := arrive_short hn hJ (ω := p.1) (z := c.1) (fun h' => he (.inl h')) hr
    rw [max_eq_left (mem_sites.mp hz)] at hh
    exact mem_sites.mpr hh.le
  obtain ⟨hx₁,hx₂,hk'⟩ := option_step hk
  have hd := slope_le (ω := p.2) (n := n) (D := D) (y := z+c.1)
    (fun h' => he (.inr ⟨hz,h'⟩)) hs (by unfold x; omega)
  have hq' : (score q:ℝ) ≤ flatLevel (z+c.1) p.2 :=
    le_flat (z := c.1) h h₀ hb (by simpa using hq)
  have hk'' : (k:ℝ) ≤ 1 := by exact_mod_cast hk'
  rw [Prizes.arrive_coe hr,WithBot.coe_le_coe] at hx
  have h₁ := Prizes.prefix_le hr hp.legal
  unfold value earned
  change _ ≤ J.free (KPZ.join p) - _ + _
  linarith only [hx,hq',hk'',(abs_le.mp hd).1,h₁]

theorem maximal (h : Annulus.Sampled S y) (ha : -c.2 ∈ S) (h₀ : 0 ∈ S)
    (hb : (N:ℝ)-c.2 ∈ S) (hs : 0 ≤ c.2) (ht : c.2 ≤ N)
    (hn : 8 ≤ (n:ℝ)) (hz : c.1 ∈ sites n) (hJ : ∀ i ∈ J.indices, J.site i ∈ sources n)
    (hp : Marks.Marked (cuts N (c,y))) (he : cuts N (c,y) ∉ exception n c.1 D)
    (hL : D+1 ≤ L) : Maximal J N c y L :=
  ⟨fun _ _ hi hw => upper h ha h₀ hb hs ht hi hw,attained h ha h₀ hb hs ht J,
    fun _ _ _ _ _ hi hw hk hq => (option_bound h ha h₀ hb hn hz hJ hp he hi hw hk hq).trans
      (add_le_add le_rfl hL)⟩

end Geometry

end Coordinates

end Response

end
end KPZ
