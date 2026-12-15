module

public import KPZ.Response.AnnulusWitness

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {g : Ratio} {r : ℕ → ℝ≥0} {x i z o : ℤ} {C p Y Q M H L N a : ℝ}
    {m : ℕ} {j : Fin m} {S U : Set ℝ} {y : Input} {w f u v : List Move}
    {J P : Coarse.Problem N} {T : Fin m → Set Input}

def Tracked (g : Ratio) (S : Set ℝ) (r : ℕ → ℝ≥0) (i x : ℤ)
    (m : ℕ) (y : Input) (z : ℤ) (w : List Move) :=
  ∃ X, Track g S r i x m y X ∧ ∀ k ≤ 3*m+1, Stop y (atCut r i k) z w (X k)

def Ratio.radius (g : Ratio) (H Y p : ℝ) := (1+(g.K:ℝ))*(128*H*Y^p)

theorem Ratio.radius_ge (g : Ratio) (hH : 1 ≤ H) (hY : 1 ≤ Y) (hp : 1 ≤ p) :
    1 ≤ g.radius H Y p := by
  unfold radius
  exact one_le_mul_of_one_le_of_one_le (by simp)
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hH)
        (one_le_rpow hY (zero_le_one.trans hp)))

def Ratio.Detects (g : Ratio) (C p H Y M Q : ℝ) (r : ℝ≥0) :=
  ∀ {S : Set ℝ} {t : ℝ} {x : ℤ} {y : Input},
    (g.zone S r t x).Control g.ε C p Y y → Sampled S y →
      (g.zone S r t x).Corridor r (g.radius H Y p) M Q y

theorem Tracked.witness (h : Tracked g S r i x m y (J.site z) w)
    (hr : Schedule g r) (hs : Shrinks g r) (hy : Sampled S y)
    (hH : 1 ≤ H) (hh : g.Hop C p H) (hp : 1 ≤ p) (hY : 1 ≤ Y)
    (hQ : 4 ≤ Q) (hd : g.Detects C p H Y M Q (r (target j)))
    (hf : (frame Q (r (target j)) i x).Ready S N)
    (ha : 0 ≤ atCut r i (target j+1)) (hi : (i:ℝ) ≤ N)
    (hG : y ∈ g.good S r i x C p Y T j) (hL : L ≤ beta (r (target j)))
    (hJ : J.Valid y) (hw : J.Near y L z w) :
    ∃ e, Coarse.Witness (frame Q (r (target j)) i x) S y
      (Q*beta (r (target j))) J e ∧ e.i = z ∧ ∃ f, w = e.p++f := by
  obtain ⟨X,ht,hx⟩ := h
  have hj := target_hi j
  have hv := ht.bound hr hs hH hh hp hY hG
  have h₀ := zero_lt_one.trans_le (hr.large (target j))
  obtain ⟨h₁,h₂⟩ := Ratio.endpoints (hr.large (target j)) hv
  have hu : atCut r i (target j+1) = (i:ℝ)-g.K*(r (target j):ℝ) := by
    rw [atCut,hr.next_coe]
  have h₃ := g.child_span (x := x) h₀ (hu ▸ ht.times (target j+1) (by omega))
    (ht.times (target j) (by omega))
  have h₄ := (g.frame_inside Q (r (target j)) i x)
  rw [← hu] at h₃ h₄
  have h₅ := sub_le_self (i:ℝ) (r (target j)).coe_nonneg
  exact (hd (Ratio.good_center hG) hy).witness hf hQ h₀ hL hJ hw h₃ ha (h₅.trans hi)
    (hr.before _ _) h₄.1 h₄.2 (hx _ (by omega)) (hx (target j) (by omega)) h₁ h₂

theorem event (hr : Schedule g r) (hs : Shrinks g r) (hy : Sampled S y)
    (hH : 1 ≤ H) (hh : g.Hop C p H) (hp : 1 ≤ p) (hY : 1 ≤ Y)
    (hQ : 4 ≤ Q) (hd : g.Detects C p H Y M Q (r (target j)))
    (hf : (frame Q (r (target j)) i x).Ready S N)
    (ha : 0 ≤ atCut r i (target j+1)) (hi : (i:ℝ) ≤ a) (ha' : a ≤ N)
    (hG : y ∈ g.good S r i x C p Y T j) (hL : L ≤ beta (r (target j)))
    (hJ : J.Valid y) (hP : P.Valid y) (hw : J.Near y L z (w++f)) (hu : P.Near y L o (u++v))
    (hU : Coarse.Sound U y) (hS : S ⊆ U) (ht : a ∈ U)
    (hp₁ : Segment (read y 0 a) (J.site z) w) (hp₂ : Segment (read y 0 a) (P.site o) u)
    (hn : Coarse.Apart (read y 0 a) (J.site z) w (P.site o) u)
    (h₁ : Tracked g S r i x m y (J.site z) (w++f))
    (h₂ : Tracked g S r i x m y (P.site o) (u++v)) :
    y ∈ Coarse.Event (frame Q (r (target j)) i x) S (Q*beta (r (target j))) J P ∩ T j := by
  obtain ⟨e,he,hz,he'⟩ := h₁.witness hr hs hy hH hh hp hY hQ hd hf ha (hi.trans ha') hG hL hJ hw
  obtain ⟨e',hf',ho,hf''⟩ := h₂.witness hr hs hy hH hh hp hY hQ hd hf ha (hi.trans ha') hG hL hP hu
  have h₃ : (frame Q (r (target j)) i x).low ≤ a := by
    simp only [frame,Coarse.Frame.low]
    linarith only [hi,(r (target j)).coe_nonneg]
  exact ⟨⟨e,e',he,hf',apart_before hU (hS hf.initial) (hS hf.start) ht hf.lo h₃
    he hf' hp₁ hp₂ hz ho he' hf'' hn⟩,hG.1⟩

end Annulus

end Coordinates

end Response

end
end KPZ
