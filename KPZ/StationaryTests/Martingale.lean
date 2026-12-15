module

public import KPZ.StationaryTests.Factor
public import Mathlib.Probability.Martingale.Basic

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

def pinned (l r : ℝ) (s : Icc l r) : Line → ℝ := Mixing.gap l s

def history (l r : ℝ) : Filtration (Icc l r) (inferInstance : MeasurableSpace Line) :=
  Filtration.natural (pinned l r) (fun _ => (Mixing.measurable_gap _ _).stronglyMeasurable)

/-- The filtration uses the increments from the left endpoint of the interval. -/
def SpatialMartingale (σ : LineLaw) : Prop :=
  ∀ l r : ℝ, l < r → Martingale (pinned l r) (history l r) (σ : Measure Line)

private theorem cancel {T : Type} [Preorder T] {P : T → Line → ℝ}
    {ℱ : Filtration T (inferInstance : MeasurableSpace Line)}
    (h : Martingale P ℱ (σ : Measure Line)) {i j : T} (hij : i ≤ j)
    {φ : Line → ℝ} (hp : Measurable[ℱ i] φ) :
    Mixing.weighted σ φ (P j - P i) = 0 := by
  let X := P j - P i
  let μ := (σ : Measure Line)
  have hi : Integrable X μ := (h.integrable j).sub (h.integrable i)
  have hz : μ[X | ℱ i] =ᵐ[μ] 0 := by
    refine (condExp_sub (h.integrable j) (h.integrable i) _).trans ?_
    simpa only [sub_self] using (h.condExp_ae_eq hij).sub (h.condExp_ae_eq (le_refl i))
  let B := (ContinuousLinearMap.lsmul ℝ (E := ℂ) ℝ).flip
  let F := fun f => phase (φ f)
  have hm : StronglyMeasurable[ℱ i] F :=
    (Mixing.measurable_phase.comp hp).stronglyMeasurable
  have he (f) : B (F f) (X f) = phase (φ f) * ↑(X f) := by
    change X f • phase (φ f) = _
    rw [Complex.real_smul,mul_comm]
  have hI : Integrable (fun f => B (F f) (X f)) μ := by
    simp_rw [he]
    exact Mixing.phase_integrable_mul (hp.mono (ℱ.le i) le_rfl) hi
  have hB := condExp_bilin_of_stronglyMeasurable_left B hm hI hi
  have h0 : μ[fun f => B (F f) (X f) | ℱ i] =ᵐ[μ] (fun _ => 0) := by
    refine hB.trans ?_
    filter_upwards [hz] with f hf
    simp only [hf,Pi.zero_apply,map_zero]
  have hi' := integral_congr_ae h0
  rw [integral_condExp (ℱ.le i),integral_zero] at hi'
  simp_rw [he] at hi'
  exact hi'

theorem SpatialMartingale.mean (h : SpatialMartingale σ) : Mixing.MeanTest σ := by
  intro a b hab ι _ l r θ hx
  obtain ⟨z,hz⟩ := (((finite_range l).union (finite_range r)).insert a).bddBelow
  have hza : z ≤ a := hz (mem_insert _ _)
  have hzb := hza.trans_lt hab
  let i : Icc z b := ⟨a,hza,hab.le⟩
  let j : Icc z b := ⟨b,hzb.le,le_rfl⟩
  let φ := fun f => ∑ k, θ k * Mixing.gap (l k) (r k) f
  have hm := h z b hzb
  have hg {x : ℝ} (hzx : z ≤ x) (hxa : x ≤ a) :
      Measurable[history z b i] (Mixing.gap z x) := by
    let t : Icc z b := ⟨x,hzx,hxa.trans hab.le⟩
    exact (hm.stronglyAdapted.stronglyMeasurable_le (show t ≤ i from hxa)).measurable
  have hp : Measurable[history z b i] φ := by
    apply Finset.measurable_fun_sum
    intro k _
    apply Measurable.const_mul
    have hl := hg (hz (mem_insert_of_mem _ (Or.inl (mem_range_self k)))) (hx k).1
    have hr := hg (hz (mem_insert_of_mem _ (Or.inr (mem_range_self k)))) (hx k).2
    rw [show Mixing.gap (l k) (r k) = Mixing.gap z (r k) - Mixing.gap z (l k) by
      ext; simp [Mixing.gap]]
    exact hr.sub hl
  have he := cancel hm (show i ≤ j from hab.le) hp
  rw [show pinned z b j - pinned z b i = Mixing.gap a b by ext; simp [pinned,Mixing.gap,i,j]] at he
  exact he

def MartingaleLimits (ρ : ProbabilityMeasure Profile) : Prop :=
  ∀ {κ : ℕ → ℕ} {A W : Curve} {σ : LineLaw} {ν : FieldLaw},
    Converges ρ κ A W σ ν → SpatialMartingale σ

theorem MartingaleLimits.brownian (h : MartingaleLimits ρ) (hρ : StationarySlopes ρ) :
    BrownianLimits ρ := by
  intro κ A W σ ν hs
  exact Mixing.brownian hρ hs (SpatialMartingale.mean (h hs))

private theorem past_bridge {l r : ℝ} {i j : Icc l r} (h : i < j) :
    history l r i ≤ MeasurableSpace.comap (Drift.bridge i j) inferInstance := by
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  have he : pinned l r t = Mixing.gap l t ∘ Drift.bridge i j := by
    funext f
    simp only [pinned,Mixing.gap,Function.comp_apply,Drift.bridge,ContinuousMap.coe_mk,
      Drift.segment_left (show i.val ≤ j.val from h.le) (show t.val ≤ i.val from ht),
      Drift.segment_left (show i.val ≤ j.val from h.le) i.property.1,sub_sub_sub_cancel_right]
  rw [he]
  exact ((Mixing.measurable_gap l t).comp (Measurable.of_comap_le le_rfl)).comap_le

theorem spatial_martingale (hb : Brownian.Law σ V) : SpatialMartingale σ := by
  intro l r _
  have ha : StronglyAdapted (history l r) (pinned l r) :=
    Filtration.stronglyAdapted_natural _
  refine ⟨ha,?_⟩
  intro i j hij
  have hi : Integrable (pinned l r i) (σ : Measure Line) :=
    (Drift.gap_gaussian hb l i).integrable
  have hr := (history l r).le i
  have h0 := condExp_of_stronglyMeasurable hr (ha i) hi
  rcases hij.eq_or_lt with rfl|hij
  · exact EventuallyEq.of_eq h0
  have hI := indep_of_indep_of_le_right
    (Drift.bridge_independent hb (show i.val < j.val from hij)).symm (past_bridge hij)
  have hc := condExp_indep_eq (Drift.continuous_gap i j).measurable.comap_le hr
    (f := Drift.gap i j) (Measurable.of_comap_le le_rfl).stronglyMeasurable hI
  have hz : (∫ f, Drift.gap i j f ∂(σ : Measure Line)) = 0 := by
    unfold Drift.gap
    rw [integral_sub (hb.gaussian.hasGaussianLaw_eval _).integrable
      (hb.gaussian.hasGaussianLaw_eval _).integrable,hb.centered,hb.centered,sub_zero]
  rw [hz] at hc
  rw [show pinned l r j = pinned l r i + Drift.gap i j by
    ext; simp only [pinned,Mixing.gap,Pi.add_apply,Drift.gap]; ring]
  refine (condExp_add hi (Drift.gap_gaussian hb i j).integrable _).trans ?_
  rw [h0]
  filter_upwards [hc] with f hf
  simp [hf]

theorem BrownianLimits.martingale (h : BrownianLimits ρ) : MartingaleLimits ρ := by
  intro κ A W σ ν hs
  obtain ⟨_,_,hb⟩ := h hs
  exact spatial_martingale hb

end
end KPZ.StationaryTests
