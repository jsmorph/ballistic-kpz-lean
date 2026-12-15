module

public import KPZ.Corner.Peaks.Defs
public import KPZ.Corner.Scaling
public import KPZDirectedLandscape.TASEP.Height.Bounds2
public import KPZ.Geodesics.Grid

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Peaks

open KPZDirectedLandscape.TASEP

variable {k : ℕ} (h : PackedWedge k) (t : Positive) (x b : ℝ) (i : Fin (k+1))

def target (h : PackedWedge k) (ε t : Positive) (x b : ℝ) : Cell :=
  let j := (observationLabel h ε t x b-1).toNat
  (j + latticeObservation h ε x,j)

theorem target_diff (ε : Positive) :
    (target h ε t x b).1 - (target h ε t x b).2 = latticeObservation h ε x := by
  simp [target]

theorem target_sum (ε : Positive) (hl : 0 < observationLabel h ε t x b) :
    ((target h ε t x b).1:ℝ) + (target h ε t x b).2 =
      2*(observationLabel h ε t x b:ℝ) + latticeObservation h ε x - 2 := by
  have he : (target h ε t x b).1 + (target h ε t x b).2 =
      2*observationLabel h ε t x b + latticeObservation h ε x - 2 := by
    simp only [target]
    omega
  exact_mod_cast he

private theorem coordinate (y : ℝ) :
    Tendsto (fun n => (⌊2*y/(mesh n).val⌋ : ℝ)/(2*(n:ℝ)^2)) atTop (𝓝 y) := by
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num)
  apply (Geodesics.round_tendsto ht y).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [(mesh_eq hn).1,one_div,div_inv_eq_mul,mul_comm (2:ℝ) y,mul_assoc]

theorem source_space :
    Tendsto (fun n => (((source h (mesh n) i).1:ℝ)-(source h (mesh n) i).2)/(2*(n:ℝ)^2))
      atTop (𝓝 (h.time 0 - h.time i)) := by
  apply (coordinate _).congr
  intro n
  rw [← Int.cast_natCast (source h (mesh n) i).2,← Int.cast_sub,source_diff]
  rfl

theorem target_space :
    Tendsto (fun n => (((target h (mesh n) t x b).1:ℝ)-(target h (mesh n) t x b).2)/
      (2*(n:ℝ)^2)) atTop (𝓝 (x + h.time 0)) := by
  apply (coordinate _).congr
  intro n
  rw [← Int.cast_natCast (target h (mesh n) t x b).2,← Int.cast_sub,target_diff]
  rfl

private theorem label :
    Tendsto (fun n => 2*(observationLabel h (mesh n) t x b:ℝ)/(n:ℝ)^3)
      atTop (𝓝 t.val) := by
  apply ((packed_label_doubled_scaled_tendsto h t x b).comp mesh_tendsto).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_def]
  rw [(mesh_eq hn).2,(mesh_eq hn).1]
  field_simp

theorem label_pos :
    ∀ᶠ n : ℕ in atTop, 0 < observationLabel h (mesh n) t x b := by
  filter_upwards [(label h t x b).eventually_const_lt t.property,eventually_gt_atTop 0]
    with n hl hn
  field_simp at hl
  exact_mod_cast (show 0 < (observationLabel h (mesh n) t x b:ℝ) by linarith only [hl])

theorem target_time :
    Tendsto (fun n => (((target h (mesh n) t x b).1:ℝ)+(target h (mesh n) t x b).2)/
      (n:ℝ)^3) atTop (𝓝 t.val) := by
  have hd : Tendsto (fun n => (latticeObservation h (mesh n) x:ℝ)/(n:ℝ)^3)
      atTop (𝓝 0) := by
    apply (((coordinate (x+h.time 0)).const_mul 2).div_atTop tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold latticeObservation
    field_simp
  have h₀ : Tendsto (fun n : ℕ => 2/(n:ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have he := ((label h t x b).add hd).sub h₀
  rw [add_zero,sub_zero] at he
  apply he.congr'
  filter_upwards [label_pos h t x b] with n hn
  rw [target_sum _ _ _ _ _ hn,sub_div,add_div]

end Peaks

end
end KPZ.Corner
