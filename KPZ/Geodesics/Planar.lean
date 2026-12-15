module

public import KPZ.Geodesics.Interior

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}
  {ι : Type*} {l₀ : Filter ι} {X : ι → Model K B R C p r L}
  {x' y' : ℝ}

theorem Planar.passage (h : Planar ρ) {a d : ℤ} (hi : i ≤ j) (hm : m ≤ o)
    (h₁ : reaches false (ρ (a,d)) i o) (h₂ : reaches false (ρ (a,d)) j m)
    (h₃ : reaches false (ρ (a,d)) i m) (h₄ : reaches false (ρ (a,d)) j o) :
    Endpoint.passage a d i m ρ + Endpoint.passage a d j o ρ ≤
      Endpoint.passage a d i o ρ + Endpoint.passage a d j m ρ := by
  obtain ⟨v,hv⟩ := h₁.exists
  obtain ⟨w,hw⟩ := h₂.exists
  obtain ⟨p,hp⟩ := h₃.exists
  obtain ⟨q,hq⟩ := h₄.exists
  have hh := h a d i j m o hi hm
  simp only [scoreAt,Bool.false_eq_true,↓reduceIte] at hv hw hp hq
  rw [hv,hw,hp,hq] at hh
  have hh : v+w ≤ p+q := WithBot.coe_le_coe.mp (show ((v+w:ℕ):WithBot ℕ) ≤ ↑(p+q) from hh)
  have hh' : (v:ℝ)+w ≤ p+q := by exact_mod_cast hh
  simp only [Endpoint.passage,Q0,score0,hv,hw,hp,hq]
  let T := speed*(duration a d:ℝ)
  change T-p+(T-q) ≤ T-v+(T-w)
  linarith only [hh']

theorem Model.planar (Y : Model K B R C p r L) (h₁ : i ≤ j) (h₂ : m ≤ o)
    (hi : reaches false (Y.clocks (Y.time s,Y.time t)) i o)
    (hj : reaches false (Y.clocks (Y.time s,Y.time t)) j m)
    (hm : reaches false (Y.clocks (Y.time s,Y.time t)) i m)
    (ho : reaches false (Y.clocks (Y.time s,Y.time t)) j o) :
    Y.score s t i o + Y.score s t j m ≤ Y.score s t i m + Y.score s t j o := by
  unfold score
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonpos_left (Y.regular.order.passage h₁ h₂ hi hj hm ho)
    (neg_nonpos.mpr (inv_pos.mpr Y.law.amplitude).le)

theorem Model.join (Y : Model K B R C p r L) (hs : Y.time s < Y.time u)
    (ht : Y.time u < Y.time t) (h₁ : reaches false (Y.clocks (Y.time s,Y.time u)) i m)
    (h₂ : reaches false (Y.clocks (Y.time u,Y.time t)) m o) :
    Y.score s u i m + Y.score u t m o ≤ Y.score s t i o := by
  have h := Y.regular.coherent.combine (mem_grid _) (mem_grid _) (mem_grid _)
    (Int.cast_le.mpr hs.le) (Int.cast_le.mpr ht.le) h₁ h₂
  unfold score
  rw [← mul_add]
  exact mul_le_mul_of_nonpos_left h.2 (neg_nonpos.mpr (inv_pos.mpr Y.law.amplitude).le)

def Monge (F : Passage) := ∀ s t : ℝ, ∀ h : s < t, ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
  fieldAt F s t h x y' + fieldAt F s t h x' y ≤
    fieldAt F s t h x y + fieldAt F s t h x' y'

def Superadditive (F : Passage) := ∀ s u t : ℝ, ∀ hs : s < u, ∀ ht : u < t, ∀ x z y : ℝ,
  fieldAt F s u hs x z + fieldAt F u t ht z y ≤ fieldAt F s t (hs.trans ht) x y

theorem Supported.monge (h : Supported B F) (hB : 1 ≤ B) : Monge F := by
  intro s t hst x x' y y' hx hy
  obtain ⟨K,h₁,h₂,h₃,h₄⟩ := ((interiors hst x y').and
    ((interiors hst x' y).and ((interiors hst x y).and (interiors hst x' y')))).exists
  obtain ⟨Y⟩ := h K h₁.size
  have hu := Y.tends
  apply le_of_tendsto_of_tendsto ((hu.read hB hst x y').add (hu.read hB hst x' y))
    ((hu.read hB hst x y).add (hu.read hB hst x' y'))
  filter_upwards [hu.feasible hB h₁,hu.feasible hB h₂,hu.feasible hB h₃,hu.feasible hB h₄]
    with j ha hb hc hd
  exact (Y.models j).planar ((Y.models j).site_mono hx) ((Y.models j).site_mono hy) ha hb hc hd

theorem Supported.superadditive (h : Supported B F) (hB : 1 ≤ B) : Superadditive F := by
  intro s u t hs ht x z y
  obtain ⟨K,h₁,h₂⟩ := ((interiors hs x z).and (interiors ht z y)).exists
  obtain ⟨Y⟩ := h K h₁.size
  have hu := Y.tends
  apply le_of_tendsto_of_tendsto ((hu.read hB hs x z).add (hu.read hB ht z y))
    (hu.read hB (hs.trans ht) x y)
  filter_upwards [hu.feasible hB h₁,hu.feasible hB h₂,hu.ordered hs,hu.ordered ht]
    with j ha hb hc hd
  exact (Y.models j).join hc hd ha hb

end
end KPZ.Geodesics
