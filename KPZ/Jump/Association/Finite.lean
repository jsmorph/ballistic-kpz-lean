module

public import KPZ.Jump.Association.Endpoint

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

namespace Association

variable {s₀ : Finset ℝ} {φ ψ : Line → ℝ}

theorem Endpoint.independent (h : Endpoint x y l r z s₀) (hb : Brownian.Law σ V) :
    IndepFun (pin l r) (Drift.gap z y) (σ : Measure Line) := by
  have hl := h.pivot.1.trans h.pivot.2
  rcases h.side with ⟨rfl,hy⟩|⟨rfl,hy⟩
  · have hi := Jump.independent hb (a := ![z,y]) (b := ![r,z])
      (by intro i;fin_cases i;exact hl;exact hy.le)
      (by intro i j hij;fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    have hg : Drift.gap z y = (fun f : Line => -f z) ∘ pin y z := by
      funext f
      simp only [Function.comp_apply,pin_inside (right_mem_Icc.mpr hy.le),Drift.gap,neg_sub]
    rw [hg]
    exact (hi.indepFun (show (0:Fin 2) ≠ 1 by decide)).comp measurable_id
      (continuous_eval_const _).measurable.neg
  exact pin_gap_indep hb hl hy.le

theorem Endpoint.diagonal (h : Endpoint x y l r z s₀) (f : Line) :
    Ordered x (insert y s₀) (joined l r y z (f,f)) f ∧
      Ordered x (insert y s₀) f (joined l r y z (f,f)) := by
  have he (i) (hi : i ∈ insert y s₀) :
      joined l r y z (f,f) i - joined l r y z (f,f) x = f i - f x := by
    rw [joined_inside h.pivot]
    rcases Finset.mem_insert.mp hi with rfl|hi
    · rw [h.outside,Drift.gap];ring
    rw [joined_inside (h.inside _ hi),sub_sub_sub_cancel_right]
  exact ⟨fun i hi => (he i hi).le,fun i hi => (he i hi).ge⟩

theorem Endpoint.resample (h : Endpoint x y l r z s₀) (hb : Brownian.Law σ V)
    (hφ : Test 1 φ) (he : ∀ f, φ f = φ (joined l r y z (f,f))) :
    (∫ f, φ f ∂(σ : Measure Line)) =
      ∫ w, φ (joined l r y z w) ∂(σ : Measure Line).prod σ := by
  have hi : MeasurePreserving (pin l r) (σ : Measure Line) ((σ : Measure Line).map (pin l r)) :=
    ⟨measurable_pin _ _,rfl⟩
  have hj : MeasurePreserving (Drift.gap z y) (σ : Measure Line)
      ((σ : Measure Line).map (Drift.gap z y)) := ⟨(continuous_gap _ _).measurable,rfl⟩
  have hm : MeasurePreserving (fun f => (pin l r f,Drift.gap z y f)) (σ : Measure Line)
      (((σ : Measure Line).map (pin l r)).prod ((σ : Measure Line).map (Drift.gap z y))) :=
    ⟨hi.measurable.prodMk hj.measurable,(h.independent hb).map_prod_eq_prod_map_map
      hi.measurable.aemeasurable hj.measurable.aemeasurable⟩
  have hc := hφ.measurable.comp (measurable_combine l r y)
  rw [integral_congr_ae (ae_of_all _ he)]
  exact (mean_map hm hc).trans (mean_map (hi.prod hj) hc).symm

theorem Endpoint.associated (h : Endpoint x y l r z s₀) (hb : Brownian.Law σ V)
    (hs : Associated σ x s₀) : Associated σ x (insert y s₀) := by
  intro φ ψ hφ hψ he
  have hf (f) : φ f = φ (joined l r y z (f,f)) :=
    le_antisymm (he _ _ (h.diagonal f).1).1 (he _ _ (h.diagonal f).2).1
  have hg (f) : ψ f = ψ (joined l r y z (f,f)) :=
    le_antisymm (he _ _ (h.diagonal f).2).2 (he _ _ (h.diagonal f).1).2
  unfold Opposite
  rw [h.resample hb hφ hf,h.resample hb hψ hg,h.resample hb (hφ.mul hψ)
    (fun f => congrArg₂ (·*·) (hf f) (hg f))]
  have hF := hφ.comp (measurable_joined l r y z)
  have hG := hψ.comp (measurable_joined l r y z)
  apply product_opposite hF hG
  · intro f g i
    have ho : Ordered x s₀ f f := fun _ _ => le_rfl
    rcases le_total (Drift.gap z y g) (Drift.gap z y i) with hh|hh
    · have hm := he _ _ (h.ordered (v := (f,g)) (w := (f,i)) ho hh)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm.1) (sub_nonpos.mpr hm.2)
    have hm := he _ _ (h.ordered (v := (f,i)) (w := (f,g)) ho hh)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm.1) (sub_nonneg.mpr hm.2)
  apply hs _ _ (hF.integrate_right (σ : Measure Line)) (hG.integrate_right (σ : Measure Line))
  intro f g hfg
  have hi (i) := he _ _ (h.ordered (v := (f,i)) (w := (g,i)) hfg le_rfl)
  have hm (f : Line) : Measurable (fun i : Line => (f,i)) := measurable_const.prodMk measurable_id
  exact ⟨integral_mono ((hF.comp (hm g)).integrable _) ((hF.comp (hm f)).integrable _)
      (fun i => (hi i).1),
    integral_mono ((hG.comp (hm f)).integrable _) ((hG.comp (hm g)).integrable _)
      (fun i => (hi i).2)⟩

theorem finite (h : Brownian.Law σ V) (x : ℝ) (s : Finset ℝ) : Associated σ x s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : ∃ w ∈ s, w ≠ x
    · obtain ⟨y,hy,l,r,z,he⟩ := endpoint hs
      simpa only [Finset.insert_erase hy] using
        he.associated h (ih _ (Finset.erase_ssubset hy))
    push Not at hs
    exact associated_zero _ _ hs

end Association

end
end KPZ.Jump
