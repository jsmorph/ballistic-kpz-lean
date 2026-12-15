module

public import KPZ.Response.HorizonTop

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

open Coarse

variable {g : Descent} {d : ComparisonData} {S : Set ℝ} {y : Input} {D l j : ℕ}
    {c : Center} {N : ℝ≥0} {a b v : ℝ} {x i : ℤ} {w p q : List Move}
    {A : Constants d g}

structure Estimates (A : Constants d g) (l j : ℕ) (a b : ℝ) (i : ℤ) (p : List Move) : Prop where
  boxed : Boxed (g.stage l j) (A.size l j) i p
  slope : g.A*|((endpoint i p:ℝ)-i)/(b-a)| ≤ 1/2
  shape : bill (1/2) (b-a) ((endpoint i p:ℝ)-i) ≤ A.L^(j+A.J)*beta (g.stage l j)
  upper : -earned a b p ≤ (1+d.ε)*bill (1/2) (b-a) ((endpoint i p:ℝ)-i) +
    (1+surcharge*A.budget l j)*beta (g.stage l j)

theorem Horizon.estimates (h : Horizon d S y D l c N) (hw : Candidate S y l c N x w)
    (hg : A.Gentle l) (hk : g.index l j < D) (hm : Limited A S y l c N x w j)
    (ha : Stage g S c N l j a b) (hp : Part y (-c.2) a b (N-c.2) x w i p) :
    Estimates A l j a b i p := by
  have hs := hm ha hp
  obtain ⟨h₁,h₂,h₃⟩ := small_speed (hg j).2 (dyad_pos _) ha.length hs
  have h₄ : bill (1/2) (b-a) ((endpoint i p:ℝ)-i) ≤ A.L^(j+A.J)*beta (g.stage l j) := by
    rw [ha.length]
    exact A.shape (dyad_pos _) h₃ hs
  have hc := h.competes hw ha.toInterior hp
  have ht : a < b := sub_pos.mp (ha.length.trans_gt (g.stage_pos l j))
  have hu (M : ℝ) (hM : 0 ≤ M) (hb : Boxed (g.stage l j) M i p) :=
    h.toTested.cost hk ha.window ht hM hp.middle hb h₂ hc (g.index_ge l j)
  have hh := A.scale
  have h₅ : Boxed (g.stage l j) (A.size l j) i p := by
    obtain ⟨z,hz,hz'⟩ := h.anchor hw ha.toAround hp
    refine A.control h.toTested hk ha.window hp.middle (by positivity) zero_le_one ?_
      ⟨z,hz,transport_site (g.index_ge l j) hz'⟩
    intro M hM hb
    have h₆ := hu M hM hb
    have h₇ := mul_le_mul_of_nonneg_right d.small (cone_half.bill_nonneg (sub_nonneg.mpr ht.le)
      ((endpoint i p:ℝ)-i))
    linarith only [h₄,h₆,h₇]
  exact ⟨h₅,h₁,h₄,hu _ (A.size_pos l j).le h₅⟩

theorem Horizon.compare (h : Horizon d S y D l c N) (he : d.ε = g.ε)
    (hk : g.index l j < D) (ha : Stage g S c N l j a b)
    (hm : Estimates A l j a b i (p++q)) (hv : v ∈ S) (h₁ : 1 ≤ v-a) (h₂ : 1 ≤ b-v)
    (hp : Segment (read y a v) i p) (hq : Segment (read y v b) (endpoint i p) q) :
    (1-g.ε)*(bill (1/2) (v-a) ((endpoint i p:ℝ)-i) +
      bill (1/2) (b-v) ((endpoint i (p++q):ℝ)-endpoint i p)) ≤
      (1+g.ε)*bill (1/2) (b-a) ((endpoint i (p++q):ℝ)-i) +
      (1+(surcharge+2)*A.budget l j)*beta (g.stage l j) := by
  obtain ⟨hp',hq'⟩ := pieces hm.boxed
  have h₃ : a ≤ v := by linarith only [h₁]
  have h₄ : v ≤ b := by linarith only [h₂]
  have h₅ := h.price hk (ha.window.sub ha.left hv le_rfl h₃ h₄) h₁ (A.size_pos l j).le hp hp'
  have h₆ := h.price hk (ha.window.sub hv ha.right h₃ h₄ le_rfl) h₂ (A.size_pos l j).le hq hq'
  have h₇ := hm.upper
  rw [earned_append a v b] at h₇
  rw [he] at h₅ h₆ h₇
  rw [← endpoint_append] at h₆
  unfold Constants.budget Descent.stage at h₇ ⊢
  linarith only [h₅,h₆,h₇]

end Shell

end Coordinates

end Response

end
end KPZ
