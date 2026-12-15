module

public import KPZ.ResponseTilt.Depth
public import KPZ.ResponseTilt.Shift

@[expose] public section

namespace KPZ.ResponseTilt

open Response Equilibrium MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

variable {V t : ℝ≥0} {ω : Slice} {u p : ℝ} {x : Heights} {i : ℤ} {R : ℕ}

private theorem both (V : ℝ≥0) (i : ℤ) (u : ℝ) :
    Integrable (fun x => exp (u * walk i x) + exp (-u * walk i x)) (walkLaw V) :=
  ((walk_law V i).integrable_comp_of_integrable
    (integrable_exp_mul_gaussianReal u)).add
    ((walk_law V i).integrable_comp_of_integrable (integrable_exp_mul_gaussianReal (-u)))

private theorem window_exp (V : ℝ≥0) (R : ℕ) (u : ℝ) :
    Integrable (fun x => exp (u * windowSup walk R x)) (walkLaw V) ∧
    (∫ x, exp (u * windowSup walk R x) ∂walkLaw V) ≤
      2 * exp ((2 + (V:ℝ)*u^2/2) * R) := by
  let f := fun i x => exp (u * walk i x) + exp (-u * walk i x)
  have hi : Integrable (fun x => ∑ i ∈ window 0 R, f i x) (walkLaw V) :=
    integrable_finsetSum _ fun i _ => both V i u
  have hb (x : Heights) :
      exp (u * windowSup walk R x) ≤ ∑ i ∈ window 0 R, f i x := by
    obtain ⟨i,hj,he⟩ := Finset.exists_mem_eq_sup'
      (s := window 0 R) ⟨0,by simp [mem_window]⟩ (fun i => |walk i x|)
    rw [windowSup,he]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => f i x) (fun j _ => by unfold f; positivity) hj)
    unfold f
    rcases le_total 0 (walk i x) with ha|ha
    · rw [abs_of_nonneg ha]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos ha,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le
  have hx : Integrable (fun x => exp (u * windowSup walk R x)) (walkLaw V) := by
    have hm := measurable_windowSup measurable_walk R
    refine hi.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [norm_of_nonneg (exp_pos _).le]
    exact hb x
  refine ⟨hx,(integral_mono hx hi hb).trans ?_⟩
  rw [integral_finsetSum _ (fun i _ => both V i u)]
  let a := (V:ℝ)*u^2/2
  calc
    _ ≤ ∑ _i ∈ window 0 R, 2*exp (a*R) := by
      apply Finset.sum_le_sum
      intro i hi
      have h₁ : (i.natAbs : ℝ) ≤ R := by
        rw [mem_window,sub_zero] at hi
        exact_mod_cast hi
      have h₂ (s : ℝ) : (∫ x, exp (s*walk i x) ∂walkLaw V) =
          exp (((V:ℝ)*s^2/2)*i.natAbs) := by
        rw [← mgf,mgf_gaussianReal (walk_law V i).hasLaw]
        push_cast
        ring_nf
      have h₃ (s : ℝ) : Integrable (fun x => exp (s*walk i x)) (walkLaw V) :=
        (walk_law V i).integrable_comp_of_integrable (integrable_exp_mul_gaussianReal _)
      rw [integral_add (h₃ u) (h₃ (-u)),h₂,h₂,neg_sq,← two_mul]
      exact mul_le_mul_of_nonneg_left
        (exp_monotone (mul_le_mul_of_nonneg_left h₁ (by positivity))) (by norm_num)
    _ ≤ 2 * exp ((2 + a) * R) := by
      rw [Finset.sum_const,nsmul_eq_mul,window_card,add_mul,exp_add]
      push_cast
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2*R)) (exp_pos (a*R)).le
      linarith

structure Radius (t : ℝ≥0) (r : Slice → ℕ) : Prop where
  measurable : Measurable r
  moments : ∀ u : ℝ, 0 ≤ u → Integrable (fun ω => exp (u * r ω)) (clocks t)

theorem radius_reach (t : ℝ≥0) : Radius t reach :=
  ⟨measurable_reach,fun _ hu => reach_exp t hu⟩

theorem radius_const (t : ℝ≥0) (R : ℕ) : Radius t (fun _ => R) :=
  ⟨measurable_const,fun _ _ => integrable_const _⟩

theorem radius_min (t : ℝ≥0) (R : ℕ) : Radius t (fun ω => min R (reach ω)) := by
  refine ⟨by fun_prop,fun u hu => (reach_exp t hu).mono' (by fun_prop) ?_⟩
  filter_upwards with ω
  rw [norm_of_nonneg (exp_pos _).le]
  exact exp_monotone (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _)) hu)

def envelope (r : Slice → ℕ) (w : Heights × Slice) :=
  2 * windowSup walk (r w.2) w.1 + r w.2

variable {r : Slice → ℕ}

theorem envelope_nonneg (r : Slice → ℕ) (w : Heights × Slice) : 0 ≤ envelope r w :=
  add_nonneg (mul_nonneg zero_le_two (windowSup_nonneg _ _ _)) (Nat.cast_nonneg _)

theorem measurable_envelope (hr : Measurable r) : Measurable (envelope r) := by
  have hm : Measurable (fun z : Heights × ℕ => windowSup walk z.2 z.1) :=
    measurable_from_prod_countable_left fun i => measurable_windowSup measurable_walk i
  exact (measurable_const.mul (hm.comp
    (measurable_fst.prodMk (hr.comp measurable_snd)))).add
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hr.comp measurable_snd))

theorem Radius.exp_envelope (hr : Radius t r) (V : ℝ≥0) (hu : 0 ≤ u) :
    Integrable (fun w => Real.exp (u * envelope r w)) (sampleLaw V t) := by
  have hm := measurable_envelope hr.measurable
  apply (integrable_prod_iff' (by fun_prop : AEStronglyMeasurable
    (fun w => Real.exp (u * envelope r w)) (sampleLaw V t))).mpr
  simp only [Real.norm_of_nonneg (exp_pos _).le]
  simp only [envelope,mul_add u,← mul_assoc u,Real.exp_add]
  refine ⟨Eventually.of_forall fun ω => (window_exp V (r ω) (u*2)).1.mul_const _,?_⟩
  let a := 2 + (V:ℝ)*(u*2)^2/2
  have ha : 0 ≤ a+u := by unfold a; positivity
  have hmeas : Measurable (fun ω => ∫ x, Real.exp (u*2 * windowSup walk (r ω) x) *
      Real.exp (u * r ω) ∂walkLaw V) :=
    (show Measurable (fun R : ℕ => ∫ x, Real.exp (u*2 * windowSup walk R x) *
      Real.exp (u * R) ∂walkLaw V) from .of_discrete).comp hr.measurable
  refine ((hr.moments _ ha).const_mul 2).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [norm_of_nonneg (integral_nonneg (fun x => by positivity)),integral_mul_const,
    add_mul a,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (window_exp V (r ω) (u*2)).2 (exp_pos _).le

end
end KPZ.ResponseTilt
