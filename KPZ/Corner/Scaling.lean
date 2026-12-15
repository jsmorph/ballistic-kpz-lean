module

public import KPZ.Corner.Packed.Defs
public import KPZDirectedLandscape.KPZFixedPoint.WalkClt.GeometricLaw
import KPZDirectedLandscape.TASEP.Height.Bounds2
import KPZ.Geodesics.Grid

@[expose] public section

namespace KPZ.Corner

open Filter Topology KPZDirectedLandscape.TASEP KPZDirectedLandscape.KPZFixedPoint
noncomputable section

def mesh (n : ℕ) : Positive := ⟨1 / (max (n:ℝ) 1)^2, by
  have : 0 < max (n:ℝ) 1 := zero_lt_one.trans_le (le_max_right _ _)
  exact one_div_pos.mpr (pow_pos this _)⟩

def duration (ε t : Positive) : ℝ := 2*t.val/(ε.val * Real.sqrt ε.val)

private theorem mesh_eq {n : ℕ} (hn : 0 < n) :
    (mesh n).val = 1/(n:ℝ)^2 ∧ Real.sqrt (mesh n).val = 1/(n:ℝ) := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  simp [mesh,max_eq_left h,Real.sqrt_sq (Nat.cast_nonneg n)]

theorem mesh_tendsto : Tendsto mesh atTop positiveAtZero := by
  rw [positiveAtZero,tendsto_comap_iff,tendsto_nhdsWithin_iff]
  refine ⟨?_,Eventually.of_forall fun n => (mesh n).property⟩
  have h := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (mesh_eq hn).1.symm

private theorem position_limit (x : ℝ) :
    Tendsto (fun n => (latticeObservation packed (mesh n) x:ℝ)/(2*(n:ℝ)^2))
      atTop (𝓝 x) := by
  have h : Tendsto (fun n : ℕ => 2*(n:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num)
  apply (Geodesics.round_tendsto h x).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [observation_zero,(mesh_eq hn).1,one_div,div_inv_eq_mul,mul_comm (2:ℝ) x,mul_assoc]

private theorem position_vanishes (x : ℝ) :
    Tendsto (fun n => (latticeObservation packed (mesh n) x:ℝ)/(n:ℝ)^3)
      atTop (𝓝 0) := by
  apply (((position_limit x).const_mul 2).div_atTop tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

private theorem label_limit (t : Positive) (x b : ℝ) :
    Tendsto (fun n => 2*(observationLabel packed (mesh n) t x b:ℝ)/(n:ℝ)^3)
      atTop (𝓝 t.val) := by
  apply ((packed_label_doubled_scaled_tendsto packed t x b).comp mesh_tendsto).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_def]
  rw [(mesh_eq hn).2,(mesh_eq hn).1]
  field_simp

theorem eventually_indices (t : Positive) (x b : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < observationLabel packed (mesh n) t x b ∧
      0 < observationLabel packed (mesh n) t x b + latticeObservation packed (mesh n) x := by
  have h := label_limit t x b
  have h' := h.add ((position_vanishes x).const_mul 2)
  rw [mul_zero,add_zero] at h'
  have ht : 0 < t.val := t.property
  filter_upwards [h.eventually_const_lt ht,h'.eventually_const_lt ht,eventually_gt_atTop 0]
    with n hk hm hn
  field_simp at hk hm
  have ha : 0 < (observationLabel packed (mesh n) t x b:ℝ) := by linarith only [hk]
  have hb : 0 < (observationLabel packed (mesh n) t x b:ℝ) + latticeObservation packed (mesh n) x :=
    by linarith only [hm]
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩

private theorem indices (t : Positive) (x b : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (idxM (mesh n) t x b:ℝ) - idxK (mesh n) t x b =
        latticeObservation packed (mesh n) x ∧
      (idxM (mesh n) t x b:ℝ) + idxK (mesh n) t x b =
        2*(observationLabel packed (mesh n) t x b:ℝ)+latticeObservation packed (mesh n) x-2 := by
  filter_upwards [eventually_indices t x b] with n hn
  have hm : (idxM (mesh n) t x b:ℤ) =
      observationLabel packed (mesh n) t x b + latticeObservation packed (mesh n) x - 1 :=
    Int.toNat_of_nonneg (by have := hn.2; omega)
  have hk : (idxK (mesh n) t x b:ℤ) = observationLabel packed (mesh n) t x b - 1 :=
    Int.toNat_of_nonneg (by have := hn.1; omega)
  rw [← Int.cast_natCast,← Int.cast_natCast (idxK _ _ _ _),hm,hk]
  push_cast
  constructor <;> ring

theorem scaled_space (t : Positive) (x b : ℝ) :
    Tendsto (fun n => ((idxM (mesh n) t x b:ℝ)-idxK (mesh n) t x b)/(2*(n:ℝ)^2))
      atTop (𝓝 x) := by
  apply (position_limit x).congr'
  filter_upwards [indices t x b] with n hn
  rw [hn.1]

theorem scaled_time (t : Positive) (x b : ℝ) :
    Tendsto (fun n => ((idxM (mesh n) t x b:ℝ)+idxK (mesh n) t x b)/(n:ℝ)^3)
      atTop (𝓝 t.val) := by
  have h₀ : Tendsto (fun n : ℕ => (2:ℝ)/(n:ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have h := ((label_limit t x b).add (position_vanishes x)).sub h₀
  rw [add_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [indices t x b] with n hn
  rw [hn.2,sub_div,add_div]

private theorem threshold_bounds (t : Positive) (x b : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let v := (duration (mesh n) t - 2*((idxM (mesh n) t x b:ℝ)+idxK (mesh n) t x b)) /
        (2*(n:ℝ))
      b ≤ v ∧ v ≤ b+2/n := by
  filter_upwards [indices t x b,eventually_gt_atTop 0] with n hi hn
  have hp : 0 < (n:ℝ) := by positivity
  let d := t.val / ((mesh n).val * Real.sqrt (mesh n).val)
  let r := (d - (latticeObservation packed (mesh n) x:ℝ) - b*n)/2
  have hl : observationLabel packed (mesh n) t x b = ⌈r⌉ := by
    unfold r d
    rw [label_zero,observation_zero,(mesh_eq hn).2,one_div (n:ℝ),div_inv_eq_mul]
  have h₁ := Int.le_ceil r
  have h₂ := Int.ceil_lt_add_one r
  dsimp only
  rw [hi.2,hl,show duration (mesh n) t = 2*d by rw [duration,mul_div_assoc],
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),
    add_mul,← mul_assoc (2/(n:ℝ)),mul_right_comm (2/(n:ℝ)),div_mul_cancel₀ _ hp.ne']
  unfold r at *
  constructor <;> linarith only [h₁,h₂]

theorem scaled_threshold (t : Positive) (x b : ℝ) :
    Tendsto (fun n => (duration (mesh n) t -
      2*((idxM (mesh n) t x b:ℝ)+idxK (mesh n) t x b))/(2*(n:ℝ))) atTop (𝓝 b) := by
  have h := tendsto_const_nhds (x := b) |>.add (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    ((threshold_bounds t x b).mono fun _ h => h.1) ((threshold_bounds t x b).mono fun _ h => h.2)

end
end KPZ.Corner
