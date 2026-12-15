module

public import KPZ.Response.AnnulusFrequency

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

def atCut (r : ℕ → ℝ≥0) (i : ℤ) (k : ℕ) := i - (r k:ℝ)

variable {g : Ratio} {r : ℕ → ℝ≥0} {i x : ℤ} {S : Set ℝ} {C p H Y : ℝ}
    {m : ℕ} {T : Fin m → Set Input} {X : ℕ → ℤ} {y : Input}

structure Track (g : Ratio) (S : Set ℝ) (r : ℕ → ℝ≥0) (i x : ℤ)
    (m : ℕ) (y : Input) (X : ℕ → ℤ) : Prop where
  times : ∀ k ≤ 3*m+1, atCut r i k ∈ S
  arcs : ∀ k < 3*m, Arc (r k) (atCut r i (k+2)) (atCut r i (k+1)) (atCut r i k)
    (X (k+2)) (X (k+1)) (X k) y
  speed : ∀ k < 3*m,
    g.A*|((X k:ℝ)-X (k+2))/(atCut r i k - atCut r i (k+2))| ≤ 1/2
  first : g.value (r 0) x (X 1) (X 0) ≤ 2^m
  last : g.value (r (3*m)) x (X (3*m+1)) (X (3*m)) ≤ 2^m

namespace Schedule

variable (hr : Schedule g r)

include hr

theorem next_coe (k : ℕ) : (r (k+1):ℝ) = g.K*(r k:ℝ) := by simp [hr.next k]

theorem before (i : ℤ) (k : ℕ) : (r k:ℝ) ≤ atCut r i k - atCut r i (k+1) := by
  unfold atCut
  rw [hr.next_coe k]
  linarith only [mul_le_mul_of_nonneg_right g.size (r k).coe_nonneg,(r k).coe_nonneg]

theorem lt (i : ℤ) (k : ℕ) : atCut r i (k+1) < atCut r i k :=
  sub_pos.mp ((NNReal.coe_pos.mpr (zero_lt_one.trans_le (hr.large k))).trans_le (hr.before i k))

theorem ratio (i : ℤ) (k : ℕ) : atCut r i k - atCut r i (k+2) =
    (g.K+1)*(atCut r i k - atCut r i (k+1)) := by
  unfold atCut
  rw [hr.next_coe,hr.next_coe]
  ring

theorem start (i : ℤ) (k : ℕ) :
    (g.zone S (r k) i x).u = atCut r i (k+2) := by
  simp only [Ratio.zone,atCut,hr.next_coe (k+1),hr.next_coe k]

end Schedule

def Shrinks (g : Ratio) (r : ℕ → ℝ≥0) :=
  ∀ k, 64*g.A*spatialWidth (g.K*(g.K*r k)) ≤ g.K*spatialWidth (g.K*r k)

theorem shrink_at (g : Ratio) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ r, Schedule g r → t ≤ r 0 → Shrinks g r := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp g.shrink
  filter_upwards [eventually_ge_atTop T] with t ht r hr h₀ k
  exact hT _ ((ht.trans h₀).trans ((hr.mono (Nat.zero_le k)).trans (g.le _)))

theorem Track.recurrence (h : Track g S r i x m y X)
    (hr : Schedule g r) (hs : Shrinks g r) (hH : 1 ≤ H) (hh : g.Hop C p H)
    (k : ℕ) (hk : k+1 < 3*m) (hY : 1 ≤ Y)
    (hy : (g.zone S (r (k+1)) i x).Control g.ε C p Y y) :
    g.value (r (k+1)) x (X (k+2)) (X (k+1)) ≤
      (g.value (r k) x (X (k+1)) (X k) + g.value (r (k+2)) x (X (k+3)) (X (k+2)))/8 +
      64*(H*Y^p) := by
  have ha := h.times (k+3) (by omega)
  have hb := h.times (k+2) (by omega)
  have hd := h.times (k+1) (by omega)
  have hu := (hr.start (S := S) (x := x) i (k+1)).le
  have hv := (hr.lt i (k+1)).le
  have hw := (hr.lt i (k+2)).le
  have h₁ : (r (k+1):ℝ) ≤ atCut r i (k+2)-atCut r i (k+3) :=
    (NNReal.coe_le_coe.mpr (hr.mono (Nat.le_succ (k+1)))).trans (hr.before _ _)
  have h₂ : atCut r i (k+1)-atCut r i (k+2) ≤ g.K*(r (k+1):ℝ) := by
    unfold atCut
    rw [hr.next_coe (k+1)]
    linarith only [(r (k+1)).coe_nonneg]
  have h₃ := hh (hr.large (k+1)) hY (hs _) hy
    ⟨ha,hb,hu,hr.lt _ _,hv⟩ ⟨hb,hd,hu.trans hw,hr.lt _ _,le_rfl⟩
    h₁ (hr.before _ _) h₂ (hr.ratio _ _) (h.arcs _ hk) (h.speed _ hk)
  rw [hr.next (k+1),hr.next k]
  rw [hr.next k] at h₃
  exact g.contract (hr.large k) (by positivity) h₃

variable {j : Fin m}

theorem Track.bound (h : Track g S r i x m y X)
    (hr : Schedule g r) (hs : Shrinks g r) (hH : 1 ≤ H) (hh : g.Hop C p H)
    (hp : 1 ≤ p) (hY : 1 ≤ Y) (hy : y ∈ g.good S r i x C p Y T j) :
    g.value (r (target j)) x (X (target j+1)) (X (target j)) ≤ 128*H*Y^p := by
  let V (k : ℕ) := g.value (r k) x (X (k+1)) (X k)
  have hp' := zero_lt_one.trans_le hp
  have hR := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 128) hH) (one_le_rpow hY hp'.le)
  apply geometric_bound (V := V) (target_lo j) (target_hi j).le hR h.first h.last
  intro k hk
  apply (h.recurrence hr hs hH hh k hk (tilt_ge hp' hY _ _) (hy.2 _ hk)).trans_eq
  rw [tilt_power hp' hY]
  unfold V
  ring

theorem Ratio.endpoints {t : ℝ≥0} {k l : ℤ} {R : ℝ}
    (ht : 1 ≤ t) (h : g.value t x l k ≤ R) :
    distanceAt t x l ≤ (1+(g.K:ℝ))*R ∧ distanceAt t x k ≤ (1+(g.K:ℝ))*R := by
  have ht' := zero_lt_one.trans_le ht
  have hk := ht'.trans_le (g.le t)
  have h₁ := distanceAt_nonneg ht' x k
  have h₂ := distanceAt_nonneg hk l k
  have he := (g.value_nonneg ht' x l k).trans h
  unfold value at h
  have h₃ : distanceAt t x k ≤ R := by linarith only [h,h₂]
  have h₄ : distanceAt (g.K*t) l k ≤ R := by linarith only [h,h₁,h₂]
  have h₅ := (div_le_iff₀ (spatialWidth_pos hk)).mp h₄
  have h₆ := h₅.trans (mul_le_mul_of_nonneg_left (g.upper ht').2 he)
  have h₇ := (div_le_iff₀ (spatialWidth_pos ht')).mp h₃
  refine ⟨?_,h₃.trans (le_mul_of_one_le_left he (by simp))⟩
  rw [distanceAt,div_le_iff₀ (spatialWidth_pos ht')]
  have ha := abs_sub_le (l:ℝ) k x
  rw [abs_sub_comm (l:ℝ) k] at ha
  linarith only [h₆,h₇,ha]

theorem Ratio.good_center (hy : y ∈ g.good S r i x C p Y T j) :
    (g.zone S (r (target j)) i x).Control g.ε C p Y y := by
  have hi := target_hi j
  simpa [tilt,offset] using hy.2 (target j) (by omega)

end Annulus

end Coordinates

end Response

end
end KPZ
