module

public import KPZ.Jump.Force.Tent

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

namespace Force

def Forced (M δ x : ℝ) (τ : Time) (y : ℝ) (w : Pair) :=
  ∀ v ∈ Icc (-M) M, δ^2 ≤ |v-x| → offer τ w y v + δ ≤ offer τ w y x

def probability (σ : LineLaw) (ν : FieldLaw) (M δ x : ℝ) (τ : Time) (y : ℝ) :=
  (σ.prod ν : Measure Pair).real {w | Forced M δ x τ y w}

theorem closed_forced {Ω : Type*} [TopologicalSpace Ω] {Y : Ω → ℝ} {w : Ω → Pair}
    (hY : Continuous Y) (hw : Continuous w) (M δ x : ℝ) (τ : Time) :
    IsClosed {p | Forced M δ x τ (Y p) (w p)} := by
  simp only [Forced,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le
    ((continuous_offer continuous_const hw hY continuous_const).add continuous_const)
    (continuous_offer continuous_const hw hY continuous_const)

theorem measurable_forced (M δ x : ℝ) (τ : Time) (y : ℝ) :
    MeasurableSet {w | Forced M δ x τ y w} :=
  (closed_forced continuous_const continuous_id M δ x τ).measurableSet

theorem probability_test (σ : LineLaw) (ν : FieldLaw) (M δ x : ℝ) (τ : Time) :
    Test 1 (probability σ ν M δ x τ) :=
  partial_test (σ.prod ν : Measure Pair)
    (closed_forced continuous_snd continuous_fst M δ x τ).measurableSet

theorem forced_of_competitive (hδ : 0 < δ) (h : Competitive M (10*δ) x τ y w) :
    Forced M δ x τ y (addDrift (tent x δ) w) := by
  intro v hv hi
  have he := h v hv
  unfold offer at he ⊢
  simp only [addDrift,ContinuousMap.add_apply]
  linarith only [he,tent_value hδ hi,hδ]

theorem Forced.distance (h : Forced M δ x τ y w) (hδ : 0 < δ)
    (hv : v ∈ Icc (-M) M) (he : offer τ w y x ≤ offer τ w y v) : |v-x| < δ^2 := by
  by_contra! hi
  linarith only [h v hv hi,hδ,he]

theorem force_cost (h : Brownian.Law σ 2) (ν : FieldLaw) (N : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ M δ x : ℝ, 0 < δ → ∀ τ : Time, ∀ y : ℝ,
      chance σ ν M (10*δ) x τ y ≤ u * probability σ ν M δ x τ y + 1/u^N := by
  filter_upwards [eventually_ge_atTop (moment (N+1+1)),eventually_gt_atTop (0:ℝ)] with
    u hu hu' M δ x hδ τ y
  refine le_trans ?_ ((tent_cost h ν hδ x hu' (N+1) (measurable_forced M δ x τ y)).trans
    (add_le_add le_rfl ?_))
  · exact measureReal_mono (fun _ hw => forced_of_competitive hδ hw) (measure_ne_top _ _)
  rw [pow_succ u N]
  field_simp
  exact hu

end Force

def center (M g : ℝ) (i : ℕ) := clamp (-M) M (location M g i)

theorem center_mem (hM : 1 ≤ M) (g : ℝ) (i : ℕ) :
    center M g i ∈ Icc (-M) M := clamp_mem (by linarith) _

theorem center_close {g : ℝ} (hM : 1 ≤ M) (hg : 0 < g) (hi : i ≤ count M g) :
    |center M g i-location M g i| ≤ g := by
  obtain ⟨hl,hr⟩ := location_range hM hg hi
  unfold center clamp
  rcases le_total (location M g i) (-M) with h|h
  · rw [max_eq_right h,min_eq_left (by linarith : -M ≤ M)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [max_eq_left h]
  rcases le_total (location M g i) M with h'|h'
  · rw [min_eq_left h',sub_self,abs_zero]
    exact hg.le
  rw [min_eq_right h']
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end KPZ.Jump
