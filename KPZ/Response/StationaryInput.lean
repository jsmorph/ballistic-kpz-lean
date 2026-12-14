module

public import KPZ.Response.StartRestriction

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium

def realSlopes (y : Profile) : Heights := fun i => y i

@[fun_prop] theorem measurable_realSlopes : Measurable realSlopes :=
  Measurable.of_eval fun i => (continuous_coordinate i).measurable

theorem walk_step (x : Heights) (i : ℤ) : walk (i+1) x = walk i x + x (i+1) := by
  have he : Finset.Ioc i (i+1) = {i+1} := by
    ext j
    simp only [Finset.mem_Ioc,Finset.mem_singleton]
    omega
  have h := walk_sub (by omega : i ≤ i+1) x
  rw [he,Finset.sum_singleton] at h
  linarith

theorem walk_realSlopes (y : Profile) (i : ℤ) : walk i (realSlopes y) = pinned i y := by
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [walk_step,ih]
    simp only [pinned,pin_succ,Int.cast_add,realSlopes]
  | pred n ih =>
    have hw := walk_step (realSlopes y) (-n-1)
    have hp := pin_succ y (-n-1)
    rw [sub_add_cancel] at hw hp
    rw [ih] at hw
    simp only [pinned,hp,Int.cast_add,realSlopes] at hw ⊢
    linarith

def stationaryLaw (ρ : ProbabilityMeasure Profile) := (ρ : Measure Profile).map realSlopes

instance (ρ : ProbabilityMeasure Profile) : IsProbabilityMeasure (stationaryLaw ρ) :=
  ⟨by rw [stationaryLaw,Measure.map_apply measurable_realSlopes MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

theorem realSlopes_law (ρ : ProbabilityMeasure Profile) :
    MeasurePreserving realSlopes (ρ : Measure Profile) (stationaryLaw ρ) :=
  ⟨measurable_realSlopes,rfl⟩

variable {ρ : ProbabilityMeasure Profile}

theorem stationaryLaw_translate (hρ : StationarySlopes ρ) (a : ℤ) :
    MeasurePreserving (translate a) (stationaryLaw ρ) (stationaryLaw ρ) := by
  refine ⟨(translate_law 0 a).measurable,?_⟩
  rw [stationaryLaw,Measure.map_map (translate_law 0 a).measurable measurable_realSlopes]
  exact ((realSlopes_law ρ).comp (hρ.translation a)).map_eq

theorem stationaryLaw_integrable (hρ : StationarySlopes ρ) (i : ℤ) :
    Integrable (walk i) (stationaryLaw ρ) := by
  rw [stationaryLaw,integrable_map_measure (measurable_walk i).aestronglyMeasurable
    measurable_realSlopes.aemeasurable]
  have he : walk i ∘ realSlopes = pinned i := funext fun y => walk_realSlopes y i
  rw [he]
  exact (centered_pin hρ.integrable hρ.centered i).1

theorem initialError_pinned {R r : ℕ} {t : ℝ≥0} {δ : ℝ}
    (h : ∀ i, NormBound ((stationaryLaw ρ).prod (clocks t))
      (output walk t i - initialOutput walk t R i) 1 δ) :
    InitialError (ρ : Measure Profile) pinned t r R δ := by
  intro i _
  have hb := (h i).comp ((realSlopes_law ρ).prod (MeasurePreserving.id (clocks t)))
  have he : (output walk t i - initialOutput walk t R i) ∘ Prod.map realSlopes id =
      (output pinned t i - initialOutput pinned t R i) := by
    funext p
    simp only [Function.comp_apply,Pi.sub_apply,output,initialOutput,pricedMax,candidate,
      Prod.map,id_eq,walk_realSlopes]
  rw [he] at hb
  exact hb.mean_abs le_rfl

theorem localGain_le_initial_at (t : ℝ≥0) (R : ℕ) (a : ℝ) (x : Heights)
    {ω : Slice} (hω : Regular ω) (i : ℤ) :
    localGain t R a i (x,ω) ≤ max a (initialOutput walk t R i (x,ω) - walk i x) := by
  apply restricted_le_of_paths
  intro w hp hi
  have hp' : Path (reverse ω (window i R)) i w := by
    simpa [reverse,List.map_reverse] using hp.shift i
  have he : endpoint i w = endpoint 0 w + i := by simpa using endpoint_shift 0 i w
  have hj : endpoint i w ∈ window i R := by
    rw [he,mem_window,add_sub_cancel_right]
    simpa using hi.endpoint_mem
  have hs := initialOutput_ge walk x hω t hp' hj
  rw [he] at hs
  rw [walk_translate]
  linarith

open scoped ENNReal

theorem initialOutput_error_at {μ : Measure Heights} [IsProbabilityMeasure μ]
    (hμ : ∀ i, MeasurePreserving (translate i) μ μ) (hi : ∀ i, Integrable (walk i) μ)
    {t : ℝ≥0} {R : ℕ} {p : ℝ≥0∞} {q H B δ : ℝ}
    (hp : 1 ≤ p) (hq : 0 < q) (hH : 0 < H)
    (he : NormBound (μ.prod (clocks t)) (gain walk t 0 - localGain t R (-H) 0) p δ)
    (hl : NormBound (μ.prod (clocks t)) (localGain t R (-H) 0) (p * ENNReal.ofReal q) B)
    (i : ℤ) : NormBound (μ.prod (clocks t)) (output walk t i - initialOutput walk t R i) p
      (δ + speed*t*(B/H)^q) := by
  have h : MeasurePreserving (shiftSample i) (μ.prod (clocks t)) (μ.prod (clocks t)) :=
    (hμ i).prod (relabel_clocks _ t)
  have he' : NormBound (μ.prod (clocks t)) (gain walk t i - localGain t R (-H) i) p δ := by
    apply (he.comp h).congr
    rw [← localGain_translate t R (-H) i]
    filter_upwards [gain_translate_ae μ t i] with x hx
    exact congrArg (· - localGain t R (-H) 0 (shiftSample i x)) hx
  have hl' := hl.comp h
  rw [localGain_translate] at hl'
  let U := initialOutput walk t R i - walk i ∘ Prod.fst
  have hu : Integrable U (μ.prod (clocks t)) :=
    (initialOutput_integrable hi t R i).sub ((hi i).comp_fst _)
  have hc : ∀ᵐ x ∂μ.prod (clocks t), -(speed*t) ≤ U x ∧ U x ≤ gain walk t i x ∧
      localGain t R (-H) i x ≤ max (-H) (U x) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae t)] with x hx
    refine ⟨?_,sub_le_sub (initialOutput_le _ x.1 hx _ _ _) le_rfl,
      localGain_le_initial_at _ _ _ _ hx _⟩
    simp only [U,Pi.sub_apply,Function.comp_apply]
    linarith [initialOutput_vertical walk x t R i]
  apply (error_of_fallback hp hq (mul_nonneg speed_pos.le t.coe_nonneg) hH he' hl'
    hu.aestronglyMeasurable hc).congr
  exact Eventually.of_forall fun x => by simp [gain,U]

end Response

end
end KPZ
