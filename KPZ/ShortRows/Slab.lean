module

public import KPZ.ShortRows.Estimate

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Comparison.Endpoint Comparison.Shape Comparison.Motion
open Response Response.Coordinates Response.Coordinates.Band Response.Coordinates.Annulus

variable {p B C E m R D Y : ℝ} {s r t : ℝ≥0} {i j : ℤ}
variable {u v a b : ℝ} {S : Set ℝ} {y : Input} {Z : Zone}

namespace Layout

variable (A : Layout)

def zone (S : Set ℝ) : Zone := ⟨S,A.cut 0,A.cut A.K,0,A.r⟩
def OnRow (S : Set ℝ) (B E : ℝ) (y : Input) := Prices (A.zone S) A.s (A.D+1) B E y

theorem slab_length : A.cut A.K - A.cut 0 ≤ A.r := by
  rw [cut_zero,cut,row,add_sub_cancel_left]
  exact A.span

theorem s_le : A.s ≤ A.r :=
  NNReal.coe_le_coe.mp ((le_mul_of_one_le_left A.s_pos.le
    (show 1 ≤ A.n by exact_mod_cast A.panels)).trans A.span)

variable {A} {x t : Point} {w : List Move} {k n : ℕ}

theorem distance {i : ℤ} (hi : i ∈ A.box) : distanceAt A.r 0 i ≤ A.D+1 :=
  (div_le_iff₀ A.W_pos).mpr (by simpa using A.mem_box.mp hi)

theorem OnRow.bound (h : A.OnRow S B E y) (hp : A.q = ShortRows.price A.s)
    (hn : n ≤ A.K) (hw : Walk S y x t w)
    (hx : A.cut k ≤ x.time) (ht : t.time ≤ A.cut n)
    (hd : x.site ∈ A.box ∨ t.site ∈ A.box) (hm : 1 ≤ m) (hl : t.time-x.time ≤ m*A.s) :
    earned x.time t.time w + A.q*|(t.site:ℝ)-x.site| ≤ m*E := by
  rw [hp]
  exact h.1 hw.left hw.right ((A.cut_mono (Nat.zero_le k)).trans hx) hw.order
    (ht.trans (A.cut_mono hn)) hm hl (hd.imp distance distance) hw.path hw.stop

theorem OnRow.control (h : A.OnRow S B E y) (hp : A.q = ShortRows.price A.s)
    (hy : Coarse.Sound S y) (he : E ≤ A.L) :
    A.Control S y := by
  intro k n hk hn x t w hw hx ht hd
  rcases hk.eq_or_lt with rfl|hk
  · have he : x.time = t.time := hw.order.antisymm (ht.trans hx)
    obtain ⟨R,hR⟩ := hw.path.exists
    rw [he,hy.mesh.empty hw.right] at hR
    cases hR
    simp [← hw.stop,he,earned,score,endpoint]
  have hm : 1 ≤ (n:ℝ)-k := by
    have hi : ((k+1:ℕ):ℝ) ≤ n := Nat.cast_le.mpr hk
    push_cast at hi
    linarith
  have hl : t.time-x.time ≤ ((n:ℝ)-k)*A.s := by
    unfold cut row at hx ht
    linarith only [hx,ht]
  refine (h.bound hp hn hw hx ht hd hm hl).trans ?_
  rw [mul_comm A.L]
  exact mul_le_mul_of_nonneg_left he (zero_le_one.trans hm)

theorem OnRow.cap {P : A.Catalogue} (h : A.OnRow S B E y)
    (hp : A.q = ShortRows.price A.s) (r : P.Entry) (he : E ≤ A.top r.2.2) : P.Cap S r y := by
  rintro x t g hx ht ⟨w,hw,hi,hg⟩
  have hl : t.time-x.time ≤ 1*(A.s:ℝ) := by rw [hx,ht,cut_add]; linarith
  have hh := h.bound hp r.1.isLt hw hx.ge ht.le (.inl hi.start) le_rfl hl
  exact hg.trans (le_trans (le_add_of_nonneg_right (mul_nonneg A.price.le (abs_nonneg _)))
    (hh.trans (by simpa using he)))

theorem fits {i : ℤ} (hi : |(i:ℝ)| ≤ A.D*A.W+2*A.R) : i ∈ A.box := by
  rw [A.mem_box]
  linarith! only [hi,A.small,mul_le_mul_of_nonneg_right A.e_le A.W_pos.le,A.close]

theorem Control.confined (h : A.Control S y) (hy : Coarse.Sound S y)
    (hk : k < A.K) (hw : Walk S y x t w) (ha : A.cut k ≤ x.time) (hb : t.time ≤ A.cut (k+1))
    (hx : |(x.site:ℝ)| ≤ A.D*A.W+2*A.R) (ht : |(t.site:ℝ)| ≤ A.D*A.W+2*A.R)
    (hg : -A.L ≤ earned x.time t.time w) : inside A.box x.site w := by
  apply inside.of_visits
  rintro _ ⟨f,g,rfl,rfl⟩
  obtain ⟨b,hf,hh⟩ := hw.cut hy
  rw [hf.stop,A.mem_box]
  have h₁ := h (Nat.le_succ k) hk hf ha (hh.order.trans hb) (.inl (A.fits hx))
  have h₂ := h (Nat.le_succ k) hk hh (ha.trans hf.order) hb (.inr (A.fits ht))
  push_cast at h₁ h₂
  rw [earned_append _ b.time] at hg
  have h₃ := mul_le_mul_of_nonneg_right A.gap (mul_pos A.price A.W_pos).le
  have h₄ := mul_le_mul_of_nonneg_left
    (abs_sub_abs_le_abs_sub (b.site:ℝ) x.site) A.price.le
  apply le_of_mul_le_mul_left _ A.price
  linarith! only [h₁,h₂,h₃,h₄,hg,A.penalty,A.error,A.high,A.low,A.loss,
    mul_le_mul_of_nonneg_left hx A.price.le,A.cheap,mul_pos A.D_pos A.Z_pos,
    mul_pos A.H_pos A.Z_pos,A.Z_pos,A.F_le,mul_nonneg A.price.le
      (abs_nonneg ((t.site:ℝ)-b.site))]



theorem OnRow.reach (h : A.OnRow S B E y) (hp : A.q = ShortRows.price A.s)
    (hy : Coarse.Sound S y) (he : E ≤ A.L) (hk : k < A.K) (hx : x.time ∈ S) (ht : t.time ∈ S)
    (ha : A.cut k ≤ x.time) (hb : t.time ≤ A.cut (k+1)) (hu : (A.s:ℝ)/4 ≤ t.time-x.time)
    (hi : |(x.site:ℝ)| ≤ A.D*A.W+2*A.R) (hj : |(t.site:ℝ)| ≤ A.D*A.W+2*A.R)
    (hd : |(t.site:ℝ)-x.site| ≤ B*spatialWidth A.s) :
    Reach S A.box y x t (-A.L) := by
  have h₀ : x.time < t.time := by linarith only [hu,A.s_pos]
  have hv : (A.zone S).Span x.time t.time :=
    ⟨hx,ht,(A.cut_mono (Nat.zero_le _)).trans ha,h₀,hb.trans (A.cut_mono hk)⟩
  have hw : t.time-x.time ≤ A.s := by rw [cut_add] at hb; linarith
  obtain ⟨w,hs,hl,hg⟩ := h.2 hv hu hw (.inl (distance (A.fits hi))) hd
  have hs' : Walk S y x t w := ⟨hx,ht,h₀.le,hs,hl⟩
  have hh := (neg_le_neg he).trans hg
  exact ⟨w,hs',(h.control hp hy he).confined hy hk hs' ha hb hi hj hh,hh⟩

theorem OnRow.connect (h : A.OnRow S B E y) (hp : A.q = ShortRows.price A.s)
    (hy : Coarse.Sound S y) (he : E ≤ A.L) (hc : A.Cuts S)
    (hr : 1 ≤ A.R) (hR : 3*A.R ≤ B*spatialWidth A.s) : A.Connect S y := by
  intro j hj c hd i hi p ht hu hv hx
  have hi' : |(i:ℝ)| ≤ A.D*A.W+2*A.R := by
    linarith only [hr,hd,hi,abs_sub_abs_le_abs_sub (i:ℝ) c]
  have hx' : |(p.site:ℝ)| ≤ A.D*A.W+2*A.R := by
    linarith only [hr,hd,hx,abs_sub_abs_le_abs_sub (p.site:ℝ) c]
  have h₁ : |(p.site:ℝ)-i| ≤ B*spatialWidth A.s := by
    linarith only [hr,hR,hx,hi,abs_sub_le (p.site:ℝ) c i,abs_sub_comm c (i:ℝ)]
  have h₂ : (A.s:ℝ)/4 ≤ p.time-A.cut j := by unfold front at hu; linarith
  have h₃ : (A.s:ℝ)/4 ≤ A.cut (j+1)-p.time := by
    unfold back at hv; rw [cut_add]; linarith
  exact ⟨h.reach hp hy he hj (hc.panel _ hj.le) ht le_rfl (hv.trans (A.ends _).le)
    h₂ hi' hx' h₁,h.reach hp hy he hj ht (hc.panel _ hj)
    ((A.begins _).le.trans hu) le_rfl h₃ hx' hi' (by rw [abs_sub_comm]; exact h₁)⟩

end Layout

end
end KPZ.ShortRows
