module

public import KPZ.Reference.Point
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Set Real LPPDifferentiability
noncomputable section

private def rate (p : ℝ × ℝ) (u : ℝ) : ℝ := if p.2 ≤ u then exp (p.1-u) else 0

private theorem tail {r u : ℝ} (h : r ≤ u) :
    (expMeasure 1).real (Ioi (u-r)) = exp (r-u) := by
  rw [Measure.real,expMeasure_one_Ioi (sub_nonneg.mpr h),
    ENNReal.toReal_ofReal (exp_pos _).le,neg_sub]

private theorem last_given {p : ℝ × ℝ} (hp : 0 ≤ p.1 ∧ p.1 ≤ p.2) (t : ℝ) :
    (expMeasure 1).real {w | p.2 < p.1+w ∧ p.1+w ≤ t} =
      ∫ u in Ioc 0 t, rate p u := by
  have he : rate p = (Ici p.2).indicator (fun u => exp (p.1-u)) := by
    funext u
    simp [rate,indicator]
  have hi : Ioi p.2 ∩ Ioc 0 t = Ioc p.2 t := by
    ext u
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(hp.1.trans hp.2).trans_lt h.1,h.2⟩⟩
  rw [he,integral_indicator measurableSet_Ici,Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    Measure.restrict_restrict measurableSet_Ioi,hi]
  rcases le_or_gt p.2 t with ht|ht
  · have hs : {w | p.2 < p.1+w ∧ p.1+w ≤ t} = Ioi (p.2-p.1) \ Ioi (t-p.1) := by
      ext w
      simp only [mem_ofPred_eq,mem_sdiff,mem_Ioi,not_lt,sub_lt_iff_lt_add']
    rw [hs,measureReal_sdiff (Ioi_subset_Ioi (show p.2-p.1 ≤ t-p.1 by linarith)) measurableSet_Ioi,
      tail hp.2,tail (hp.2.trans ht),← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_comp_sub_left,integral_exp]
  · have hs : {w | p.2 < p.1+w ∧ p.1+w ≤ t} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => ht.not_ge (h.1.le.trans h.2)
    rw [hs,Ioc_eq_empty_of_le ht.le]
    simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {R S W : Ω → ℝ}

theorem last_no_ties [IsProbabilityMeasure P] (hR : Measurable R) (hS : Measurable S)
    (hW : HasLaw W (expMeasure 1) P) (hi : IndepFun W (fun ω => (R ω,S ω)) P) :
    ∀ᵐ ω ∂P, S ω ≠ R ω + W ω := by
  have h := hi.symm.hasLaw_prod (hasLaw_map (hR.prodMk hS).aemeasurable) hW
  let E := {x : (ℝ × ℝ) × ℝ | x.1.2 = x.1.1+x.2}
  have hm : MeasurableSet E := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  apply ae_iff.mpr
  simp only [ne_eq,not_not]
  refine (h.measure_eq hm).trans ?_
  rw [Measure.prod_apply hm]
  have hz (p : ℝ × ℝ) : expMeasure 1 (Prod.mk p ⁻¹' E) = 0 := by
    have he : Prod.mk p ⁻¹' E = {p.2-p.1} := by
      ext w
      change p.2 = p.1+w ↔ w = p.2-p.1
      constructor <;> intro h <;> linarith
    rw [he]
    exact withDensity_absolutelyContinuous volume (exponentialPDF 1) (measure_singleton _)
  simp only [hz,lintegral_zero]

variable {Q : Measure (ℝ × ℝ)} [IsProbabilityMeasure Q]

private theorem sections {E : Set ((ℝ × ℝ) × ℝ)} (hE : MeasurableSet E) :
    (Q.prod (expMeasure 1)).real E = ∫ p, (expMeasure 1).real (Prod.mk p ⁻¹' E) ∂Q := by
  rw [← integral_indicator_one hE,
    integral_prod (E.indicator 1) ((integrable_const (1:ℝ)).indicator hE)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  have hm : MeasurableSet (Prod.mk p ⁻¹' E) := hE.preimage (measurable_const.prodMk measurable_id)
  exact integral_indicator_one hm

private theorem rate_eq
    (hl : HasLaw (fun ω => ((R ω,S ω),W ω)) (Q.prod (expMeasure 1)) P)
    (hQ : ∀ᵐ p ∂Q, 0 ≤ p.1 ∧ p.1 ≤ p.2) (u : ℝ) :
    P.real {ω | S ω ≤ u} - P.real {ω | S ω ≤ u ∧ R ω + W ω ≤ u} =
      ∫ p, rate p u ∂Q := by
  let A := {x : (ℝ × ℝ) × ℝ | x.1.2 ≤ u}
  let B := {x : (ℝ × ℝ) × ℝ | x.1.2 ≤ u ∧ x.1.1 + x.2 ≤ u}
  have ha : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hb : MeasurableSet B := ha.inter
    (measurableSet_le (measurable_fst.fst.add measurable_snd) (measurable_const (a := u)))
  refine (congrArg₂ (· - ·) (hl.measureReal_eq ha) (hl.measureReal_eq hb)).trans ?_
  rw [← measureReal_sdiff (show B ⊆ A from fun _ h => h.1) hb,sections (ha.diff hb)]
  apply integral_congr_ae
  filter_upwards [hQ] with p hp
  by_cases h : p.2 ≤ u
  · have he : Prod.mk p ⁻¹' (A \ B) = Ioi (u-p.1) := by
      ext w
      simp [A,B,h,sub_lt_iff_lt_add']
    rw [he,tail (hp.2.trans h),rate,ite_eq_left h]
  · have he : Prod.mk p ⁻¹' (A \ B) = ∅ := by ext w; simp [A,B,h]
    rw [he,rate,ite_eq_right h]
    simp

private theorem rate_integrable (hQ : ∀ᵐ p ∂Q, 0 ≤ p.1 ∧ p.1 ≤ p.2) (t : ℝ) :
    Integrable (Function.uncurry rate) (Q.prod (volume.restrict (Ioc 0 t))) := by
  have hm : Measurable (Function.uncurry rate) :=
    Measurable.ite (measurableSet_le measurable_fst.snd measurable_snd)
      ((measurable_fst.fst.sub measurable_snd).exp) measurable_const
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hQ] with x hx
  simp only [Function.uncurry,rate]
  split
  next hu =>
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (sub_nonpos.mpr (hx.2.trans hu))
  · simp

theorem last_integral [IsProbabilityMeasure P] (hR : Measurable R) (hS : Measurable S)
    (hW : HasLaw W (expMeasure 1) P) (hi : IndepFun W (fun ω => (R ω,S ω)) P)
    (hRS : ∀ᵐ ω ∂P, 0 ≤ R ω ∧ R ω ≤ S ω) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | S ω < R ω + W ω ∧ R ω + W ω ≤ t} =
      ∫ u in (0:ℝ)..t, P.real {ω | S ω ≤ u} - P.real {ω | S ω ≤ u ∧ R ω + W ω ≤ u} := by
  let Q := P.map (fun ω => (R ω,S ω))
  have hQ : ∀ᵐ p ∂Q, 0 ≤ p.1 ∧ p.1 ≤ p.2 :=
    (ae_map_iff (hR.prodMk hS).aemeasurable
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd))).mpr hRS
  have hl := hi.symm.hasLaw_prod (hasLaw_map (hR.prodMk hS).aemeasurable) hW
  have he : MeasurableSet {x : (ℝ × ℝ) × ℝ | x.1.2 < x.1.1+x.2 ∧ x.1.1+x.2 ≤ t} :=
    (measurableSet_lt measurable_fst.snd (measurable_fst.fst.add measurable_snd)).inter
      (measurableSet_le (measurable_fst.fst.add measurable_snd) measurable_const)
  refine (hl.measureReal_eq he).trans ?_
  rw [sections he,intervalIntegral.integral_of_le ht]
  simp_rw [rate_eq hl hQ]
  rw [← integral_integral_swap (rate_integrable hQ t)]
  apply integral_congr_ae
  filter_upwards [hQ] with p hp using last_given hp t

end

end KPZ.Corner
