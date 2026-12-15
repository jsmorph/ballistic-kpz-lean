module

public import KPZ.StationaryTests.Transfer

@[expose] public section

namespace KPZ.StationaryTests

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Equilibrium Profiles Calibration Interpolation KPZDirectedLandscape
open Mixing (phase size)
open StationaryLimit (interval)
open Response (NormBound)
open scoped Intrinsic
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {σ : LineLaw} {m κ : ℕ → ℕ}
  {A W : Curve} {ν : FieldLaw} {ι : Type} {a b d : ℝ} {V : ℝ≥0}

variable {u v : ℕ → ℝ} {l r θ : ι → ℝ} {L R Θ : ℕ → ι → ℝ}

private theorem gap_limit (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (f : Line) :
    Tendsto (fun n => Mixing.gap (u n) (v n) f) atTop (𝓝 (Mixing.gap a b f)) :=
  ((f.continuous.tendsto _).comp hv).sub ((f.continuous.tendsto _).comp hu)

private theorem phase_limit {X : ℕ → Line → ℝ} {Y : Line → ℝ} (σ : LineLaw)
    (hm : ∀ n, Measurable (X n)) (ht : ∀ f, Tendsto (fun n => X n f) atTop (𝓝 (Y f))) :
    Tendsto (fun n => ∫ f, phase (X n f) ∂(σ : Measure Line)) atTop
      (𝓝 (∫ f, phase (Y f) ∂(σ : Measure Line))) :=
  tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (Mixing.measurable_phase.comp (hm n)).aestronglyMeasurable) (integrable_const _)
    (fun _ => ae_of_all _ fun _ => (Mixing.norm_phase _).le)
    (ae_of_all _ fun f => (Mixing.continuous_phase.tendsto _).comp (ht f))

variable [Fintype ι]

theorem split_limit (σ : LineLaw) (hl : ∀ i, Tendsto (fun n => L n i) atTop (𝓝 (l i)))
    (hr : ∀ i, Tendsto (fun n => R n i) atTop (𝓝 (r i)))
    (hθ : ∀ i, Tendsto (fun n => Θ n i) atTop (𝓝 (θ i))) :
    Tendsto (fun n => splitError σ (L n) (R n) (Θ n)) atTop (𝓝 (splitError σ l r θ)) := by
  have h (i : ι) (f : Line) :
      Tendsto (fun n => Θ n i * Mixing.gap (L n i) (R n i) f) atTop
        (𝓝 (θ i * Mixing.gap (l i) (r i) f)) :=
    (hθ i).mul (gap_limit (hl i) (hr i) f)
  unfold splitError
  exact (phase_limit σ (by intro n; fun_prop)
    (fun f => tendsto_finsetSum _ (fun i _ => h i f))).sub
    (tendsto_finsetProd _ (fun i _ => phase_limit σ (by intro n; fun_prop) (h i)))

theorem cross_limit (hρ : StationarySlopes ρ) (hs : Converges ρ κ A W σ ν)
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (hl : ∀ i, Tendsto (fun n => L n i) atTop (𝓝 (l i)))
    (hr : ∀ i, Tendsto (fun n => R n i) atTop (𝓝 (r i)))
    (hθ : ∀ i, Tendsto (fun n => Θ n i) atTop (𝓝 (θ i))) :
    Tendsto (fun n => cross σ (u n) (v n) (L n) (R n) (Θ n)) atTop
      (𝓝 (cross σ a b l r θ)) := by
  let M := |a|+|b|+1
  have ha : |a| < M := by unfold M; linarith [abs_nonneg b]
  have hb : |b| < M := by unfold M; linarith [abs_nonneg a]
  obtain ⟨τ,hτ⟩ := hs.width_surj ((abs_nonneg _).trans_lt ha)
  obtain ⟨_,_,hm⟩ := upper hρ le_rfl (by norm_num : (1:ℝ≥0∞) ≠ ∞)
  have hi := (hm hs τ).finite.integrable le_rfl
  rw [hτ] at hi
  unfold cross
  refine tendsto_integral_filter_of_dominated_convergence (fun f => 2*maximum M f)
    (Eventually.of_forall fun _ => by fun_prop) ?_ (hi.const_mul 2) ?_
  · filter_upwards [hu.abs.eventually (ge_mem_nhds ha),hv.abs.eventually (ge_mem_nhds hb)]
      with n hn hn'
    apply ae_of_all
    intro f
    rw [norm_mul,Mixing.norm_phase,one_mul,Complex.norm_real,Real.norm_eq_abs,Mixing.gap,two_mul]
    exact (abs_sub _ _).trans (add_le_add (le_maximum _ hn') (le_maximum _ hn))
  apply ae_of_all
  intro f
  exact ((Mixing.continuous_phase.tendsto _).comp (tendsto_finsetSum Finset.univ
    (fun i _ => (hθ i).mul (gap_limit (hl i) (hr i) f)))).mul
      ((Complex.continuous_ofReal.tendsto _).comp (gap_limit hu hv f))

end
end KPZ.StationaryTests
