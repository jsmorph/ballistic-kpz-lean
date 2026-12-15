module

public import KPZ.Geodesics.Laws.Mapping

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

namespace Laws

open Intrinsic Intervals Interpolation Fields Calibration
open KPZDirectedLandscape.FieldProbability

variable {W A : ℕ → ℝ} {k : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T : ℝ≥0}
  {i j o : ℤ} {n m : ℕ} {ρ : Timeline} {w α : ℝ}
  {q : R4up} {v : Vertex} {l : ℤ}

theorem large (hs : Scales W A B) : Tendsto W atTop atTop ∧ Tendsto A atTop atTop := by
  have hb := zero_lt_one.trans_le hs.factor
  constructor
  · apply tendsto_atTop_mono' _
      _ (((spatialWidth_tendsto beta_growth).comp tendsto_natCast_atTop_atTop).atTop_div_const hb)
    filter_upwards [hs.eventually] with n hn
    rw [div_le_iff₀ hb,mul_comm]
    exact hn.2
  apply tendsto_atTop_mono' _
    _ ((beta_growth.tendsto.comp tendsto_natCast_atTop_atTop).atTop_div_const hb)
  filter_upwards [hs.eventually] with n hn
  rw [div_le_iff₀ hb,mul_comm]
  exact hn.1.lower

def gridPoint (n : ℕ) (w : ℝ) (v : Vertex) : R4up :=
  if h : 0 < n ∧ v.2.1 < v.2.2.2 then
    ⟨embed w n v,div_lt_div_of_pos_right (Int.cast_lt.mpr h.2) (Nat.cast_pos.mpr h.1)⟩
  else ⟨(0,0,0,1),zero_lt_one⟩

theorem gridPoint_grid (hn : 0 < n) (hw : 0 < w) (hv : v.2.1 < v.2.2.2) (α : ℝ) (ρ : Timeline) :
    Intrinsic.field n w α ρ (gridPoint n w v) =
      (score0 v.1 v.2.2.1 (ρ (v.2.1,v.2.2.2))-speed*duration v.2.1 v.2.2.2)/α := by
  rw [gridPoint,dite_eq_left ⟨hn,hv⟩,field_grid hn hw α hv ρ,value,Pi.smul_apply,
    smul_eq_mul,Intrinsic.raw,ite_eq_left hv,Q0]
  ring

theorem ordered {j l : ℕ → ℤ}
    (hj : Tendsto (fun n => (j n:ℝ)/n) atTop (𝓝 s))
    (hl : Tendsto (fun n => (l n:ℝ)/n) atTop (𝓝 t)) (hst : s < t) :
    ∀ᶠ n in atTop, j n < l n := by
  filter_upwards [eventually_gt_atTop 0,hj.eventually_lt hl hst] with n hn h
  exact Int.cast_lt.mp ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp h)

theorem grid_tends {i j o l : ℕ → ℤ}
    (hi : Tendsto (fun n => (i n:ℝ)/W n) atTop (𝓝 q.1.1))
    (hj : Tendsto (fun n => (j n:ℝ)/n) atTop (𝓝 q.1.2.1))
    (ho : Tendsto (fun n => (o n:ℝ)/W n) atTop (𝓝 q.1.2.2.1))
    (hl : Tendsto (fun n => (l n:ℝ)/n) atTop (𝓝 q.1.2.2.2)) :
    Tendsto (fun n => gridPoint n (W n) (i n,j n,o n,l n)) atTop (𝓝 q) := by
  apply tendsto_subtype_rng.mpr
  apply (hi.prodMk_nhds (hj.prodMk_nhds (ho.prodMk_nhds hl))).congr'
  filter_upwards [eventually_gt_atTop 0,ordered hj hl q.property] with n hn hh
  rw [gridPoint,dite_eq_left ⟨hn,hh⟩]
  rfl

def coord (x w : ℝ) := ⌊x*w⌋

def vertex (n : ℕ) (w : ℝ) (q : R4up) : Vertex :=
  (coord q.1.1 w,coord q.1.2.1 n,coord q.1.2.2.1 w,coord q.1.2.2.2 n)

theorem time_tends (s : ℝ) : Tendsto (fun n : ℕ => (coord s n:ℝ)/n) atTop (𝓝 s) :=
  round_tendsto tendsto_natCast_atTop_atTop _

theorem vertex_tends (hw : Tendsto W atTop atTop) (q : R4up) :
    Tendsto (fun n => gridPoint n (W n) (vertex n (W n) q)) atTop (𝓝 q) :=
  grid_tends (round_tendsto hw _) (time_tends _) (round_tendsto hw _) (time_tends _)

theorem vertex_order (W : ℕ → ℝ) (q : R4up) :
    ∀ᶠ n in atTop, (vertex n (W n) q).2.1 < (vertex n (W n) q).2.2.2 :=
  ordered (time_tends _) (time_tends _) q.property

theorem shift_tends (hw : Tendsto W atTop atTop) (x y : ℝ) :
    Tendsto (fun n => ((coord x (W n)+coord y (W n):ℤ):ℝ)/W n) atTop (𝓝 (x+y)) := by
  simp only [Int.cast_add,add_div]
  exact (round_tendsto hw x).add (round_tendsto hw y)

theorem reflect_tends (hw : Tendsto W atTop atTop) (x : ℝ) :
    Tendsto (fun n => ((-coord x (W n):ℤ):ℝ)/W n) atTop (𝓝 (-x)) := by
  simp only [Int.cast_neg,neg_div]
  exact (round_tendsto hw x).neg

end Laws

end
end KPZ.Geodesics
