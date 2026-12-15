module

public import KPZ.Delay.Uniform.Difference

@[expose] public section

namespace KPZ.Delay.Uniform

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Response Equilibrium
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {ω : Slice} {t n s T : ℝ≥0} {m M U L H : ℕ}
  {x y d : ℤ} {p q : History} {A B C D ε u r δ η : ℝ}

open Comparison.Endpoint (Except)

private theorem high (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ≥0 in atTop, Except (clocks T) ε
      (fun ω => ∀ x : ℤ, |(x:ℝ)| ≤ spatialWidth T → speed*T-A*beta T ≤ flatLevel x ω) := by
  obtain ⟨C,p,δ,hC,_,hδ,h⟩ := window_bounds angular_contraction Centered.tail beta_growth
    le_rfl (le_refl (0:ℝ))
  have he := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at he
  obtain ⟨u,hu,hc⟩ := ((eventually_ge_atTop (1:ℝ)).and (he.eventually_le_const hε)).exists
  have hu' := zero_lt_one.trans_le hu
  have ht := (tendsto_rpow_atTop hδ).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  refine ⟨C*u^p,by positivity,?_⟩
  filter_upwards [h,ht.eventually_ge_atTop u] with T h ht
  have hh := (h u hu ht).trans hc
  rw [rpow_zero,one_mul,one_mul] at hh
  apply Except.eventually hh
  filter_upwards [finite_depth T] with ω hd hw x hx
  have h₁ := (hw x x hx hx).2
  unfold Q0 at h₁
  unfold flatLevel
  linarith only [(abs_le.mp h₁).2,score0_le_seed (hd x) x]

open Response.Coordinates

private theorem band (hD : 0 ≤ D) (ht : 0 < T) :
    Cylinder.InBand (window 0 ⌊D*spatialWidth T⌋₊) T 0 D := by
  intro x hx
  have h := (Nat.cast_le.mpr (mem_window.mp hx) |>.trans
    (Nat.floor_le (mul_nonneg hD (spatialWidth_pos ht).le)))
  rwa [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub] at h

private theorem large_margin (hD : 0 ≤ D) (ht : 0 < T) :
    ∀ᶠ M : ℕ in atTop, Cylinder.margin T (window 0 ⌊D*spatialWidth T⌋₊) (window 0 M) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (D*spatialWidth T+spatialWidth T)] with M hM x hx i hi
  have hu := band hD ht _ hx
  rw [Int.cast_zero,sub_zero] at hu
  have h := abs_sub_le (i:ℝ) x 0
  rw [sub_zero,sub_zero] at h
  apply mem_window.mpr
  apply (Nat.cast_le (α := ℝ)).mp
  rw [sub_zero,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  exact h.trans ((add_le_add hi hu).trans (by rw [add_comm]; exact hM))

def cutoff (T : ℝ≥0) := 10*⌈(T:ℝ)⌉₊

private theorem short (T : ℝ≥0) (x : ℤ) :
    Except (clocks T) (exp (-(T:ℝ))) (fun ω => ω ∉ Long x (cutoff T)) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((word_bound T x (cutoff T)).trans (min_le_right _ _))
  rw [ENNReal.toReal_ofReal (exp_pos _).le] at h
  unfold Comparison.Endpoint.Except
  simp only [not_not]
  refine h.trans (exp_monotone ?_)
  unfold cutoff
  push_cast
  linarith only [T.coe_nonneg,Nat.le_ceil (T:ℝ),mul_le_mul_of_nonneg_right
    exp_one_lt_three.le T.coe_nonneg]

theorem terminal (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ T : ℝ≥0 in atTop, ∀ n : ℝ≥0, 1 ≤ n → K*n ≤ (T:ℝ) →
      ∀ m : ℕ, (m:ℝ) ≤ spatialWidth n → ∀ᶠ M : ℕ in atTop,
        1-ε ≤ (historyLaw (window 0 M) T).real (Terminal m (cutoff T)) := by
  have he := show 0 < ε/6 by positivity
  obtain ⟨A,hA,ha⟩ := high he
  obtain ⟨C,u,hC,_,hb⟩ := Range.bounded
  have hr := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at hr
  obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop (1:ℝ)).and (hr.eventually_le_const he)).exists
  have hc := zero_lt_one.trans_le hC
  let D := C*(1+A+C*r^u)
  have hD : 0 ≤ D := by have := zero_lt_one.trans_le hr; unfold D; positivity
  obtain ⟨δ,hδ,h⟩ := Cylinder.meeting hD A he
  obtain ⟨K,hK,hk⟩ := close hδ he
  have hs := tendsto_exp_neg_atTop_nhds_zero.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  refine ⟨K,hK,?_⟩
  filter_upwards [h,ha,eventually_ge_atTop 1,hs.eventually_le_const he] with T h ha hT he'
    n hn hnT m hm
  have ht := zero_lt_one.trans_le hT
  have hnt : n ≤ T := NNReal.coe_le_coe.mp ((le_mul_of_one_le_left n.coe_nonneg hK).trans hnT)
  have hx : |((m:ℤ):ℝ)| ≤ spatialWidth T := by
    simpa using hm.trans (spatialWidth_mono (zero_lt_one.trans_le hn) hnt)
  let B := window 0 ⌊D*spatialWidth T⌋₊
  have hg : Except (clocks T) (ε/6) (fun ω => |flatIncrement m ω| ≤ δ*beta T) := by
    simpa only [Comparison.Endpoint.Except,not_le] using hk n T hn hnT m hm
  have hh := ((((hb T hT r hr).mono hr').and ha).and hg).and
    (((short T 0).mono he').and ((short T m).mono he'))
  filter_upwards [large_margin hD ht,eventually_ge_atTop ⌊D*spatialWidth T⌋₊] with M hE hM
  let E := window 0 M
  let Bad := Cylinder.disjointPaths (prizes m) B (speed*T-A*beta T) (δ*beta T)
  have hp : Except (clocks T) (ε/6) (fun ω => ω E ∉ Bad) := by
    unfold Comparison.Endpoint.Except
    simp only [not_not]
    change (clocks T).real ((fun ω : Slice => ω E) ⁻¹' Bad) ≤ _
    rw [(clocks_in T E).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
    exact h 0 B E (band hD ht) hE _ _ (mul_pos hδ (beta_pos _)) le_rfl
  have hf : Except (clocks T) ε (fun ω => ω E ∈ Terminal m (cutoff T)) := by
    apply ((hh.and hp).mono (by linarith)).eventually
    filter_upwards [clocks_consistent T,finite_depth T] with ω hco hd
    rintro ⟨⟨⟨⟨hw,hhi⟩,hl⟩,h₀,h₁⟩,hmiss⟩
    exact ⟨contact hco hd hw hc.le hx (hhi 0 (by simpa using (spatialWidth_pos ht).le))
      (hhi _ hx) hl hM hmiss,grade_of_short h₁ h₀ _⟩
  change (clocks T).real ((fun ω : Slice => ω E) ⁻¹' Terminal m (cutoff T))ᶜ ≤ ε at hf
  rw [probReal_compl_eq_one_sub (MeasurableSet.of_discrete.preimage (measurable_pi_apply _)),
    (clocks_in T E).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet] at hf
  linarith only [hf]

end
end KPZ.Delay.Uniform
