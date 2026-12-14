module

public import KPZ.Speed
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal
noncomputable section

def partition (z : ℝ) (t : ℝ≥0) := ∫ ω, exp (z * seed 0 ω) ∂clocks t

def logPartition (z : ℝ) (t : ℝ≥0) := log (partition z t)

def pressure (z : ℝ) := (⨆ t : ℝ≥0, logPartition z t / (t : ℝ)) - z * speed

def centeredMGF (z : ℝ) (t : ℝ≥0) :=
  ∫ ω, exp (z * ((seed 0 ω : ℝ) - speed * t)) ∂clocks t

theorem partition_seed (z : ℝ) (t : ℝ≥0) (x : ℤ) :
    (∫ ω, exp (z * seed x ω) ∂clocks t) = partition z t := by
  unfold partition
  have hf : Measurable (fun n : ℕ => exp (z * n)) := .of_discrete
  rw [← integral_map (measurable_seed x).aemeasurable hf.aestronglyMeasurable,
    seed_stationary,integral_map (measurable_seed 0).aemeasurable hf.aestronglyMeasurable]

variable {z : ℝ}

theorem partition_one_le (hz : 0 ≤ z) (t : ℝ≥0) : 1 ≤ partition z t := by
  have h := integral_mono (integrable_const (1 : ℝ)) (seed_exp_integrable t 0 hz)
    (fun ω => Real.one_le_exp (by positivity : 0 ≤ z * seed 0 ω))
  simpa [partition] using h

theorem partition_pos (hz : 0 ≤ z) (t : ℝ≥0) : 0 < partition z t :=
  zero_lt_one.trans_le (partition_one_le hz t)

theorem logPartition_nonneg (hz : 0 ≤ z) (t : ℝ≥0) : 0 ≤ logPartition z t :=
  log_nonneg (partition_one_le hz t)

theorem partition_mul_le (hz : 0 ≤ z) (s t : ℝ≥0) :
    partition z s * partition z t ≤ partition z (s+t) := by
  let E (ω : Slice) := exp (z * seed 0 ω)
  have hj : Integrable (fun p => E (join p)) ((clocks s).prod (clocks t)) :=
    (join_clocks s t).integrable_comp_of_integrable (seed_exp_integrable (s+t) 0 hz)
  calc
    _ = ∫ ω, E ω * partition z t ∂clocks s := (integral_mul_const _ E).symm
    _ ≤ ∫ ω, ∫ η, E (join (ω,η)) ∂clocks t ∂clocks s := by
      apply integral_mono_ae ((seed_exp_integrable s 0 hz).mul_const _) hj.integral_prod_left
      filter_upwards [seed_continue s t 0,hj.prod_right_ae] with ω hω hi
      obtain ⟨y,hy⟩ := hω
      calc
        _ = ∫ η, E ω * exp (z * seed y η) ∂clocks t := by
          rw [integral_const_mul,partition_seed]
        _ ≤ _ := by
          apply integral_mono_ae ((seed_exp_integrable t y hz).const_mul _) hi
          filter_upwards [hy] with η h
          change exp (z * seed 0 ω) * exp (z * seed y η) ≤ exp (z * seed 0 (join (ω,η)))
          rw [← exp_add,← mul_add,exp_le_exp]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) hz
    _ = _ := by
      rw [← integral_prod _ hj]
      exact integral_preserving (join_clocks s t) (f := E) (by unfold E; fun_prop)

theorem logPartition_super (hz : 0 ≤ z) (s t : ℝ≥0) :
    logPartition z s + logPartition z t ≤ logPartition z (s+t) := by
  have h := log_le_log (mul_pos (partition_pos hz s) (partition_pos hz t))
    (partition_mul_le hz s t)
  rwa [log_mul (partition_pos hz _).ne' (partition_pos hz _).ne'] at h

theorem logPartition_upper (hz : 0 ≤ z) (t : ℝ≥0) :
    logPartition z t / (t : ℝ) ≤ branching z := by
  rcases eq_or_ne t 0 with e|e
  · simp [e,branching,(exp_pos _).le]
  exact (div_le_iff₀ (NNReal.coe_pos.mpr (pos_of_ne_zero e))).mpr
    ((log_le_iff_le_exp (partition_pos hz t)).mpr (seed_mgf_bound t 0 hz))

theorem logPartition_limit (hz : 0 ≤ z) :
    Tendsto (fun t : ℝ≥0 => logPartition z t / (t : ℝ)) atTop (𝓝 (pressure z + z*speed)) := by
  rw [pressure, sub_add_cancel]
  exact super_rate (logPartition_nonneg hz) (logPartition_super hz) (logPartition_upper hz)

theorem logPartition_lower (hz : 0 ≤ z) (t : ℝ≥0) :
    z * mean t ≤ logPartition z t := by
  have h := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) ((seed_integrable t 0).const_mul z)
    (seed_exp_integrable t 0 hz)
  rw [integral_const_mul] at h
  exact (le_log_iff_exp_le (partition_pos hz t)).mpr h

theorem pressure_nonneg (hz : 0 ≤ z) : 0 ≤ pressure z := by
  have h := le_of_tendsto_of_tendsto' (mean_speed.const_mul z) (logPartition_limit hz)
    (fun t => by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (logPartition_lower hz t) t.coe_nonneg)
  linarith

theorem pressure_zero : pressure 0 = 0 := by
  simp [pressure,logPartition,partition]

theorem centeredMGF_eq (z : ℝ) (t : ℝ≥0) :
    centeredMGF z t = partition z t / exp (z * speed * t) := by
  simp only [centeredMGF,partition,mul_sub,exp_sub,mul_assoc,integral_div]

theorem centeredMGF_log (hz : 0 ≤ z) {t : ℝ≥0} (ht : 0 < t) :
    log (centeredMGF z t) / (t : ℝ) = logPartition z t / (t : ℝ) - z * speed := by
  rw [centeredMGF_eq,log_div (partition_pos hz t).ne' (exp_pos _).ne',log_exp,
    sub_div,mul_div_cancel_right₀ _ (NNReal.coe_pos.mpr ht).ne']
  rfl

theorem pressure_limit (hz : 0 ≤ z) :
    Tendsto (fun t : ℝ≥0 => log (centeredMGF z t) / (t : ℝ)) atTop (𝓝 (pressure z)) := by
  have h := (logPartition_limit hz).sub_const (z*speed)
  rw [add_sub_cancel_right] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun _ ht => (centeredMGF_log hz ht).symm)

theorem pressure_bound (hz : 0 ≤ z) {t : ℝ≥0} (ht : 0 < t) :
    log (centeredMGF z t) / (t : ℝ) ≤ pressure z := by
  rw [centeredMGF_log hz ht,pressure]
  refine sub_le_sub ?_ le_rfl
  apply le_ciSup _ t
  exact ⟨branching z,by rintro _ ⟨s,rfl⟩; exact logPartition_upper hz s⟩

theorem centeredMGF_le (hz : 0 ≤ z) {t : ℝ≥0} (ht : 0 < t) :
    centeredMGF z t ≤ exp (pressure z * t) := by
  have h : 0 < centeredMGF z t := by
    rw [centeredMGF_eq]
    exact div_pos (partition_pos hz t) (exp_pos _)
  exact (log_le_iff_le_exp h).mp ((div_le_iff₀ (NNReal.coe_pos.mpr ht)).mp (pressure_bound hz ht))

theorem pressure_sup (hz : 0 ≤ z) :
    pressure z = ⨆ t : Set.Ioi (0 : ℝ≥0), log (centeredMGF z t) / (t : ℝ≥0) := by
  let f : Set.Ioi (0 : ℝ≥0) → ℝ := fun t => log (centeredMGF z t) / (t : ℝ≥0)
  have hu (t) : f t ≤ pressure z := pressure_bound hz t.2
  have hb : BddAbove (Set.range f) := ⟨pressure z,by rintro _ ⟨s,rfl⟩; exact hu s⟩
  have : Nonempty (Set.Ioi (0 : ℝ≥0)) := ⟨1,one_pos⟩
  refine le_antisymm (le_of_tendsto (pressure_limit hz) ?_) (ciSup_le hu)
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact le_ciSup hb ⟨t,ht⟩

theorem poisson_exp_moment (z : ℝ) (t : ℝ≥0) :
    (∫ n : ℕ, exp (z * n) ∂poissonMeasure t) = exp ((exp z - 1) * t) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (exp z * (t : ℝ))).mul_left (exp (-t))
  rw [← exp_eq_exp_ℝ,← exp_add,show -(t : ℝ) + exp z * t = (exp z - 1) * t by ring] at h
  rw [integral_poissonMeasure,← h.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [mul_comm z,exp_nat_mul,mul_pow,smul_eq_mul]
  ring

theorem partition_lower (hz : 0 ≤ z) (t : ℝ≥0) : exp ((exp z - 1)*t) ≤ partition z t := by
  rw [← poisson_exp_moment,← integral_preserving (single_clock 0 t)
    (f := fun n : ℕ => exp (z * n)) .of_discrete]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => (exp_pos _).le)
    (seed_exp_integrable t 0 hz)
  filter_upwards [finite_depth t] with ω hω
  exact exp_monotone (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((hω 0).le_seed _)) hz)

theorem pressure_lower (hz : 0 ≤ z) : exp z - 1 - z*speed ≤ pressure z := by
  have h := (le_log_iff_exp_le (partition_pos hz 1)).mpr (partition_lower hz 1)
  have hh := pressure_bound hz (one_pos : (0 : ℝ≥0) < 1)
  rw [centeredMGF_log hz one_pos] at hh
  simp only [NNReal.coe_one,mul_one,div_one] at h hh
  exact (sub_le_sub h le_rfl).trans hh

end
end KPZ
