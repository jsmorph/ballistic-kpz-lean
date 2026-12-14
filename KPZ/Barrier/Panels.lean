module

public import KPZ.Barrier.Projection
public import KPZ.Fields.PanelFar
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields

def Decision (M : ℝ) (x : ℤ) (ξ : Slice) :=
  ∀ B : Box, (depth (ξ B) x : ℝ) ≤ M

structure Panel (m : ℕ) (E c : ℝ) (t : ℝ≥0) (x : ℤ) (ξ : Slice) : Prop where
  bound : Decision (10*((t : ℝ)+m)) x ξ
  accurate : (m : ℝ) ≤ t → ∀ y, dist x y ≤ 0.9*t → AccuratePair t x y E ξ
  far : (m : ℝ) ≤ t → ∀ y, t/4 < dist x y → 4*c*t ≤ Q0 t x y ξ

structure Panels {n : ℕ} (Z : Zone) (m L : ℕ) (E c : ℝ) (ω : Sample n) : Prop where
  coherent : Coherent ω
  good : ∀ i j, i ≤ j → j ≤ n → j ≤ i+L → ∀ x ∈ Z.domain,
    Panel m E c (j-i:ℕ) x (slab i j ω)

theorem speed_ten : speed ≤ 10 := speed_upper.trans (by
  rw [branching]
  linarith [Real.exp_one_lt_three])

variable {n i j k m L : ℕ} {ω : Sample n} {Z : Zone} {x y l u : ℤ}
  {ξ : Slice} {P : Track} {E M c : ℝ}

theorem Decision.finite (h : Decision M x ξ) : FiniteDepth ξ x :=
  ⟨⌈M⌉₊,fun B => Nat.cast_le (α := ℝ) |>.mp ((h B).trans (Nat.le_ceil _))⟩

theorem Decision.length (h : Decision M x ξ) {B : Box} {p : List Move} (hp : Path (ξ B) x p) :
    (p.length : ℝ) ≤ M := (Nat.cast_le.mpr hp.le_depth).trans (h B)

theorem Decision.limit (h : Decision M x ξ) {B : Box} (hl : Leg (ξ B) x y k) :
    dist x y + k ≤ M := by
  obtain ⟨p,hp,rfl,hs⟩ := hl
  have hd : (endpoint x p - x).natAbs + k ≤ p.length :=
    (Nat.add_le_add_left hs _).trans (decision_bound _ _)
  rw [← Nat.cast_le (α := ℝ),Nat.cast_add,cast_abs_int,Int.cast_sub] at hd
  exact hd.trans (h.length hp)

theorem Panels.localize (h : Panels Z m L E c ω) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hz : 100*(m:ℝ) ≤ Z.radius) : Local Z ω := by
  intro i x hx
  have hd := (h.good i (i+1) (by omega) i.isLt (by omega) x hx).bound Z.domain
  rw [slab_succ le_rfl i.isLt,slab_zero,List.nil_append,Nat.add_sub_cancel_left,
    Nat.cast_one,NNReal.coe_one] at hd
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem Panels.walk (h : Panels Z m L E c ω) (hp : Walk Z ω i j P)
    (hij : i ≤ j) (hj : j ≤ n) (hL : j ≤ i+L) :
    Q0 (j-i:ℕ) (P.site i) (P.site j) (slab i j ω) ≤ charge P i j ∧
    dist (P.site i) (P.site j) ≤ 10*(span i j+m) ∧ -10*(span i j+m) ≤ charge P i j := by
  have hd := (h.good i j hij hj hL _ (hp.1 i le_rfl hij)).bound
  obtain ⟨k,hk,he⟩ := hp.leg h.coherent hij hj
  rw [he,span_eq hij]
  have ha := hd.limit hk
  have hs := (Reversal.score_threshold (y := P.site j) (k := k) hd.finite).mpr
    ⟨Z.domain,hk⟩
  refine ⟨?_,by linarith only [ha,Nat.cast_nonneg (α := ℝ) k],?_⟩
  · obtain ⟨l,hl,hle⟩ := Intervals.score_above hs
    rw [Q0,score0_eq hl]
    exact sub_le_sub_left (Nat.cast_le.mpr hle) _
  linarith only [ha,dist_nonneg (P.site i) (P.site j),
    mul_nonneg speed_pos.le ((↑(j-i:ℕ):ℝ≥0).coe_nonneg)]

end
end KPZ.Barrier
