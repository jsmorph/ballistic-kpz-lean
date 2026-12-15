module

public import KPZ.Corner.Peaks.Space
public import KPZDirectedLandscape.TASEP.Pack.Wedge2

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Peaks

open KPZDirectedLandscape.TASEP

def span (p x : Cell) : ℝ := (x.1:ℝ)+x.2-p.1-p.2

def cutoff {k : ℕ} (h : PackedWedge k) (t : Positive)
    (x b : ℝ) (i : Fin (k+1)) (n : ℕ) :=
  (duration (mesh n) t - 2*span (source h (mesh n) i) (target h (mesh n) t x b))/(2*(n:ℝ))

variable {k : ℕ} (h : PackedWedge k) (t : Positive) (x b : ℝ) (i : Fin (k+1))

private theorem bounded :
    ∀ᶠ n : ℕ in atTop, b - h.height i ≤ cutoff h t x b i n ∧
      cutoff h t x b i n ≤ b - h.height i + 4/n := by
  filter_upwards [label_pos h t x b,eventually_gt_atTop 0] with n hl hn
  have hp : 0 < (n:ℝ) := by positivity
  let d := t.val / ((mesh n).val * Real.sqrt (mesh n).val)
  let a := (latticeObservation h (mesh n) x : ℝ)
  let c := (intercept h (mesh n) : ℝ)
  let r := (c - a + d - b*n)/2
  have ho : observationLabel h (mesh n) t x b = ⌈r⌉ := by
    unfold observationLabel r c a d intercept count
    rw [(mesh_eq hn).2,one_div (n:ℝ),div_inv_eq_mul]
    push_cast
    rfl
  have hs : ((source h (mesh n) i).1:ℝ)+(source h (mesh n) i).2 =
      c - latticePeakHeight h (mesh n) i := by
    unfold c
    exact_mod_cast source_sum h (mesh n) i
  have hu := latticePeakHeight_bounds h (mesh n) i
  rw [(mesh_eq hn).2,one_div (n:ℝ),div_inv_eq_mul] at hu
  have h₁ := Int.le_ceil r
  have h₂ := Int.ceil_lt_add_one r
  rw [cutoff,span,← sub_add_eq_sub_sub,hs,target_sum _ _ _ _ _ hl,ho,
    show duration (mesh n) t = 2*d by rw [duration,mul_div_assoc],
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),add_mul,
    ← mul_assoc (4/(n:ℝ)),mul_right_comm (4/(n:ℝ)),div_mul_cancel₀ _ hp.ne']
  unfold r a at *
  constructor <;> linarith only [h₁,h₂,hu.1,hu.2]

theorem cutoff_tendsto :
    Tendsto (cutoff h t x b i) atTop (𝓝 (b - h.height i)) := by
  have hu := tendsto_const_nhds (x := b - h.height i) |>.add
    (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ))
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    ((bounded h t x b i).mono fun _ h => h.1) ((bounded h t x b i).mono fun _ h => h.2)

theorem source_time :
    Tendsto (fun n => (((source h (mesh n) i).1:ℝ)+(source h (mesh n) i).2)/(n:ℝ)^3)
      atTop (𝓝 0) := by
  let r : Positive := ⟨1,zero_lt_one⟩
  have ht := target_time h r 0 0
  have he := (cutoff_tendsto h r 0 0 i).div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hl := he.add (ht.sub_const r.val)
  rw [sub_self,add_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_def,cutoff,span,duration]
  rw [(mesh_eq hn).2,(mesh_eq hn).1]
  field_simp
  ring

end Peaks

end
end KPZ.Corner
