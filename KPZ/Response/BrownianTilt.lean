module

public import KPZ.Response.Drift

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D : ℝ≥0} {B K : Ω → Line} {k : ℕ}

private theorem independent_pair {E F G : Type*}
    [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
    {X : Ω → E} {Y : Ω → F} {Z : Ω → G}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hi : IndepFun X (fun x => (Y x,Z x)) μ) (hj : IndepFun Y Z μ) :
    IndepFun (fun x => (X x,Y x)) Z μ := by
  have h : IndepFun X Y μ := hi.comp measurable_id measurable_fst
  have hl : MeasurePreserving (fun x => (X x,Y x,Z x)) μ
      ((μ.map X).prod ((μ.map Y).prod (μ.map Z))) := by
    refine ⟨hX.prodMk (hY.prodMk hZ),?_⟩
    rw [hi.map_prod_eq_prod_map_map hX.aemeasurable (hY.prodMk hZ).aemeasurable,
      hj.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable]
  have ht := (measurePreserving_prodAssoc (μ.map X) (μ.map Y) (μ.map Z)).symm
    MeasurableEquiv.prodAssoc
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hZ.aemeasurable,
    h.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
  exact (ht.comp hl).map_eq

theorem Brownian.independent_noise (h : Brownian μ B D) (hk : 0 < k)
    (hK : Measurable K) (hi : IndepFun K B μ) :
    IndepFun (K + bridge k ∘ B) (normalGap k ∘ B) μ := by
  have hj := hi.comp measurable_id ((measurable_bridge k).prodMk (measurable_normalGap k))
  have ht := independent_pair hK ((measurable_bridge k).comp h.measurable)
    ((measurable_normalGap k).comp h.measurable) hj (h.bridge_independent hk)
  exact ht.comp (φ := fun p => p.1 + p.2) (measurable_fst.add measurable_snd) measurable_id

def continuumCurrent (X : Ω → Line) (ω : Ω) := currentAt (X ω) (drift 0)

private def recover (k : ℕ) (p : Line × ℝ) : Line :=
  fun z => p.1 z + clipPosition k z / (2*k) * p.2

omit [MeasurableSpace Ω] in
private theorem recover_current (hk : 0 < k) (ω : Ω) (s : ℝ) :
    currentAt (recover k ((K + bridge k ∘ B) ω,
      (normalGap k ∘ B) ω + (↑(2*D:ℝ≥0):ℝ)*s)) (drift 0) =
    currentAt ((K+B) ω) (cutDrift ((D:ℝ)*s/k) k) := by
  unfold currentAt
  congr 1
  funext z
  simp only [recover,Pi.add_apply,Function.comp_apply,bridge,drift,cutDrift,NNReal.coe_mul,
    NNReal.coe_ofNat]
  field_simp
  ring

/-- A tilt by the increment between ±k² changes the slope only inside that window. -/
theorem Brownian.tiltedMean (h : Brownian μ B D) (hD : 0 < D)
    (hK : Measurable K) (hi : IndepFun K B μ) (hk : 0 < k) (s : ℝ) :
    Response.tiltedMean μ (continuumCurrent (K+B)) (normalGap k ∘ B) s =
      exp ((D:ℝ)*s^2) * ∫ ω, currentAt ((K+B) ω) (cutDrift ((D:ℝ)*s/k) k) ∂μ := by
  let F := fun p => currentAt (recover k p) (drift 0)
  have hF : Measurable F :=
    (measurable_currentAt _).comp (measurable_pi_iff.mpr fun _ =>
      measurable_fst.eval.add (measurable_const.mul measurable_snd))
  have he : continuumCurrent (K+B) =
      (fun ω => F ((K + bridge k ∘ B) ω,(normalGap k ∘ B) ω)) := by
    funext ω
    unfold F continuumCurrent
    congr 1
    funext z
    simp only [recover,Pi.add_apply,Function.comp_apply,bridge]
    ring
  rw [he,tiltedMean_shift (by positivity : 0 < 2*D)
    (hK.add ((measurable_bridge k).comp h.measurable)) (h.normalGap_law hk)
    (h.independent_noise hk hK hi) hF s]
  rw [show (↑(2*D:ℝ≥0) : ℝ)*s^2/2 = (D:ℝ)*s^2 by push_cast; ring]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun ω => recover_current hk ω s)

end Response

end
end KPZ
