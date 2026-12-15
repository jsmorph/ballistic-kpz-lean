module

public import KPZ.ResponseTilt.Window
public import KPZ.ResponseTilt.Walk

@[expose] public section

namespace KPZ.ResponseTilt

open Response Equilibrium MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

variable {V t : ℝ≥0} {ω : Slice} {u p : ℝ} {x : Heights} {i : ℤ} {R : ℕ}

def shifted (R : ℕ) (p : ℝ) (x : Heights) (j : ℤ) :=
  if j ∈ edges 0 R then x j + p else x j

theorem shifted_move (i : ℤ) (x : Heights) (R : ℕ) (p : ℝ) :
    |walk i (shifted R p x) - walk i x| ≤ i.natAbs * |p| := by
  have hb (s : Finset ℤ) :
      |∑ j ∈ s, shifted R p x j - ∑ j ∈ s, x j| ≤ s.card * |p| := by
    rw [← Finset.sum_sub_distrib,← nsmul_eq_mul,← Finset.sum_const]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    unfold shifted
    split <;> simp
  unfold walk
  rw [sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  have hc : ((Finset.Ioc 0 i).card:ℝ) + (Finset.Ioc i 0).card = i.natAbs := by
    rw [Int.card_Ioc,Int.card_Ioc]
    exact_mod_cast (show (i-0).toNat + (0-i).toNat = i.natAbs by omega)
  rw [← hc,add_mul]
  exact add_le_add (hb _) (hb _)

def gainAt (t : ℝ≥0) (r : Slice → ℕ) (p : ℝ) (w : Heights × Slice) :=
  gain walk t 0 (shifted (r w.2) p w.1,w.2)

variable {r : Slice → ℕ}

theorem measurable_gainAt (hr : Measurable r) (t : ℝ≥0) (p : ℝ) :
    Measurable (gainAt t r p) := by
  have h : Measurable (fun z : Heights × ℕ => shifted z.2 p z.1) := by
    apply measurable_from_prod_countable_left
    intro n
    apply Measurable.of_eval
    intro i
    simp only [shifted]
    split <;> fun_prop
  exact (gain_measurable measurable_walk t 0).comp
    ((h.comp (measurable_fst.prodMk (hr.comp measurable_snd))).prodMk measurable_snd)

theorem gainAt_bound (hω : Regular ω) (t : ℝ≥0) (r : Slice → ℕ) (p : ℝ) (x : Heights) :
    |gainAt t r p (x,ω)| ≤ (1+|p|) * envelope reach (x,ω) + |speed*t| := by
  simp only [gainAt,gain,output,walk_zero,sub_zero]
  apply (abs_sub _ _).trans
  apply add_le_add_left
  obtain ⟨B,w,hp,he⟩ := evolution_attained (fun i => walk i (shifted (r ω) p x)) hω 0
  have hh := (decision_bound 0 w).trans (hp.le_depth.trans (le_reach hω B))
  rw [sub_zero] at hh
  have hi : endpoint 0 w ∈ window 0 (reach ω) := mem_window.mpr (by omega)
  have hf := shifted_move (endpoint 0 w) x (r ω) p
  have hc : ((endpoint 0 w).natAbs:ℝ) ≤ reach ω := by
    exact_mod_cast (show (endpoint 0 w).natAbs ≤ reach ω by omega)
  have hs : (score w:ℝ) ≤ reach ω := by exact_mod_cast (show score w ≤ reach ω by omega)
  have hu := (le_abs_self _).trans (le_windowSup walk hi x)
  have hl := (sub_le_iff_le_add.mp (le_trans (le_abs_self _) hf))
  have hv := evolution_ge (fun i => walk i (shifted (r ω) p x)) hω 0
  rw [walk_zero] at hv
  rw [abs_of_nonneg hv,he]
  simp only [envelope]
  linarith only [hl,hs,hu,windowSup_nonneg walk (reach ω) x,
    mul_le_mul_of_nonneg_right hc (abs_nonneg p),
    mul_nonneg (abs_nonneg p) (windowSup_nonneg walk (reach ω) x)]

theorem exp_two (V t : ℝ≥0) :
    MemLp (fun w => exp (envelope reach w)) 2 (sampleLaw V t) := by
  have hm := measurable_envelope measurable_reach
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  simp only [sq,← exp_add,← two_mul]
  exact (radius_reach t).exp_envelope V zero_le_two

theorem gainAt_two (hr : Measurable r) (V t : ℝ≥0) (p : ℝ) :
    MemLp (gainAt t r p) 2 (sampleLaw V t) := by
  apply (((exp_two V t).const_mul (1+|p|)).add (memLp_const |speed*t|)).mono'
    (measurable_gainAt hr _ _).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae t)] with w hw
  rw [norm_eq_abs]
  exact (gainAt_bound hw t r p w.1).trans
    (add_le_add (mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right zero_le_one)
      (add_one_le_exp _)) (by positivity)) le_rfl)

theorem gain_two (V t : ℝ≥0) : MemLp (gain walk t 0) 2 (sampleLaw V t) := by
  have h : gainAt t reach 0 = gain walk t 0 := by
    ext w
    simp [gainAt,show ∀ R x, shifted R 0 x = x by intros; ext; simp [shifted]]
  rw [← h]
  exact gainAt_two measurable_reach V t 0

end
end KPZ.ResponseTilt
