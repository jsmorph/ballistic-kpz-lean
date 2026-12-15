module

public import KPZ.Response.AnnulusRatio
public import KPZ.Response.LocalInterior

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

structure Zone where
  S : Set ℝ
  u : ℝ
  v : ℝ
  c : ℤ
  n : ℝ≥0

namespace Zone

structure Span (Z : Zone) (a b : ℝ) : Prop where
  left : a ∈ Z.S
  right : b ∈ Z.S
  start : Z.u ≤ a
  time : a < b
  stop : b ≤ Z.v

def weightAt (Z : Zone) (a b : ℝ) (x : ℤ) (Y : ℝ) :=
  Comparison.Shape.weight Z.n (spanScale a b) ((x:ℝ)-Z.c) Y

def Control (Z : Zone) (ε C p Y : ℝ) (y : Input) :=
  ∀ ⦃a b⦄, Z.Span a b → ∀ i o R, Z.weightAt a b i Y ≤ R ∨ Z.weightAt a b o Y ≤ R →
    Estimate (1/2) ε (duration a b) (C*R) (C*R^p*beta (spanScale a b)) i o (read y a b)

def tiles (Z : Zone) : Set Tile :=
  {t | ⌊Z.u⌋ ≤ t.1 ∧ t.1 < ⌈Z.v⌉}

variable {Z : Zone} {a b Y C p ε : ℝ} {y w : Input}

theorem transfer (h : Set.EqOn y w Z.tiles) (hy : Z.Control ε C p Y y) :
    Z.Control ε C p Y w := by
  intro a b hs i o R hr
  have hh : read y a b = read w a b := by
    exact funext fun _ => local_read fun _ hu hv _ _ =>
      h ⟨(Int.floor_le_floor hs.start).trans hu,hv.trans_le (Int.ceil_le_ceil hs.stop)⟩
  rw [← hh]
  exact hy hs i o R hr

theorem depends (Z : Zone) (ε C p Y : ℝ) : Depends Z.tiles {y | Z.Control ε C p Y y} :=
  fun _ _ h => ⟨transfer h,transfer h.symm⟩

private theorem translate (hZ : Z.v-Z.u ≤ Z.n)
    (h : Master (1/2) ε C p ((fun a => a-Z.v) '' Z.S) Z.n Y
      (timeShift Z.v (spaceMap (Equiv.addRight Z.c) (timeline y)))) :
    Z.Control ε C p Y y := by
  intro a b hs i o R hr
  have hl : -(Z.n:ℝ) ≤ a-Z.v := by linarith only [hs.start,hZ]
  have hu : b-Z.v ≤ Z.n := by linarith only [hs.stop,Z.n.coe_nonneg]
  have ht : duration (a-Z.v) (b-Z.v) = duration a b := by
    simp [duration]
  have ht' : spanScale (a-Z.v) (b-Z.v) = spanScale a b := by simp [spanScale,ht]
  have hh := h ⟨a,hs.left,rfl⟩ ⟨b,hs.right,rfl⟩ hl (sub_lt_sub_right hs.time _) hu
    (i-Z.c) (o-Z.c) R (by simpa only [ht',Int.cast_sub,weightAt] using hr)
  simp only [ht,ht',timeShift,spaceMap,timeline,sub_add_cancel] at hh
  have he : ((o-Z.c:ℤ):ℝ)-((i-Z.c:ℤ):ℝ) = (o:ℝ)-i := by push_cast; ring
  obtain ⟨h₁,h₂,h₃⟩ := hh
  simp only [Q0_shift,score_shift,sub_add_cancel,he] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem controls (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ Z : Zone, Z.S.Countable → 1 ≤ Z.n → Z.v-Z.u ≤ Z.n →
      ∀ Y : ℝ, 1 ≤ Y → Except law (C*exp (-Y)) (Z.Control ε C p Y) := by
  obtain ⟨C,p,hC,hp,h⟩ := master Range.estimates Band.cone_half he he'
  refine ⟨C,p,hC,hp,?_⟩
  intro Z hS hn hZ Y hY
  have hm := (timeShift_law Z.v).comp ((spaceMap_law (Equiv.addRight Z.c)).comp timeline_law)
  exact ((h _ (hS.image (fun a => a-Z.v)) Z.n hn Y hY).pull hm).imp
    (fun _ hy => translate hZ hy)

end Zone

end Annulus

end Coordinates

end Response

end
end KPZ
