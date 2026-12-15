module

public import KPZ.Profiles.Discrete

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

open scoped Intrinsic
variable {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time}

variable {p₁ : Pair} {F : Intrinsic.Passage} {f : Line}

open Comparison.Endpoint
variable {P : Sample} {w : Profile} {ω : Slice}

def wins (s : ℝ≥0) (x y : ℤ) (q : Profile × Slice) :=
  ∃ l : ℕ, passageScore y x (reverse q.2) = ↑l ∧
    centeredFlow s y q = value x q.1 + l - speed*s

theorem measurable_wins (s : ℝ≥0) (x y : ℤ) :
    MeasurableSet {q | wins s x y q} := by
  simp only [wins,ofPred_exists,ofPred_and]
  refine MeasurableSet.iUnion fun l => MeasurableSet.inter ?_ ?_
  · exact (passageScore_measurable _ _ _).preimage (measurable_reverse.comp measurable_snd)
  exact measurableSet_eq_fun (measurable_centeredFlow _ _)
    ((((continuous_value _).measurable.comp measurable_fst).add measurable_const).sub measurable_const)

theorem maximizing_wins (hρ : StationarySlopes ρ) (s : ℝ≥0) :
    ∀ᵐ z ∂joint hρ, ∀ x y, Maximizes (-s) 0 x y z → wins s x y (pastState s z) := by
  filter_upwards [pastState_flow hρ s] with z hz x y hm
  obtain ⟨l,hk,he⟩ := hm
  refine ⟨l,hk,?_⟩
  rw [hz,he]
  change _ = (pin (state (-(s:ℝ)) z) x:ℝ) + l - speed*s
  linarith only [H_from_origin (-(s:ℝ)) x z]

def reachesNear (s : ℝ≥0) (y : ℤ) (D : ℝ) (q : Profile × Slice) :=
  ∃ x : ℤ, |(x:ℝ)-y| ≤ D*spatialWidth s ∧ wins s x y q

theorem measurable_reachesNear (s : ℝ≥0) (y : ℤ) (D : ℝ) :
    MeasurableSet {q | reachesNear s y D q} := by
  simp only [reachesNear,ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion fun x => (MeasurableSet.const _).inter (measurable_wins _ _ _)

theorem winner (hρ : StationarySlopes ρ) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ≥0, 1 ≤ s → ∀ y : ℤ,
      Except (initial ρ) δ (fun P => reachesNear s y D (slab s P)) := by
  obtain ⟨C,p,hC,_,h⟩ := optimizer_tail hρ angular_contraction Centered.tail beta_growth
    superlinear_loss
  have ht := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at ht
  obtain ⟨u,hu,he⟩ := ((eventually_ge_atTop 1).and (ht.eventually_lt_const hδ)).exists
  have hu' := zero_lt_one.trans_le hu
  let D := C*u^p*maxSpeed
  refine ⟨D,mul_pos (by positivity) maxSpeed_pos,fun s hs y => ?_⟩
  apply Except.pull (f := slab s) (μ := (ρ : Measure Profile).prod (clocks s))
    (P := reachesNear s y D) _ (slab_law _ _)
  change ((ρ : Measure Profile).prod (clocks s)).real {q | reachesNear s y D q}ᶜ ≤ δ
  rw [← (pastState_law hρ s).measureReal_preimage
    (measurable_reachesNear _ _ _).compl.nullMeasurableSet]
  refine le_trans (PressureBlocks.real_mono_ae ?_) ((h s hs y u hu).trans he.le)
  filter_upwards [maximizing_exists hρ (neg_nonpos.mpr s.coe_nonneg),
    maximizing_wins hρ s] with z h₁ h₂ hz
  obtain ⟨x,hx⟩ := h₁ y
  refine ⟨x,hx,?_⟩
  rw [Fields.radius,lt_div_iff₀ (mul_pos maxSpeed_pos
    (spatialWidth_pos (zero_lt_one.trans_le hs))),Int.cast_sub,← mul_assoc]
  exact lt_of_not_ge fun hn => hz ⟨x,hn,h₂ x y hx⟩

theorem winner_lower (hw : wins k x y (slab k P)) (n : ℕ) :
    discreteOffer n k P y x = output n k y P := by
  obtain ⟨l,hk,he⟩ := hw
  rw [reverse_slab] at hk
  rw [output,he,discreteOffer,score0_eq hk,NNReal.coe_natCast]
  rfl

theorem accessible_upper (hr : Regular (slab k P).2)
    (ha : passageScore y x (past k P) ≠ ⊥) (n : ℕ) :
    discreteOffer n k P y x ≤ output n k y P := by
  obtain ⟨l,hl⟩ := WithBot.ne_bot_iff_exists.mp ha
  have hl' : passageScore y x (reverse (slab k P).2) = ↑l := by
    rw [reverse_slab]
    exact hl.symm
  have h := offer_le_flow hr (pin P.1) hl'
  rw [discreteOffer,output,centeredFlow,score0_eq hl.symm,NNReal.coe_natCast]
  apply div_le_div_of_nonneg_right _ (beta_pos _).le
  exact sub_le_sub (by unfold value; exact_mod_cast h) le_rfl

end
end KPZ.Profiles
