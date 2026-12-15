module

public import KPZ.Mixing.Flat
public import KPZ.Response.StationaryInput
public import KPZ.Intervals.Future

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Comparison.Endpoint Response Equilibrium Real Intervals

variable {s : ℝ≥0} {ρ : ProbabilityMeasure Profile} {ω : Slice} {i : ℤ} {A p u : ℝ}

def coupled (s : ℝ≥0) (z : Trajectory) :=
  (realSlopes (state (-s) z),noise z (-s,0))

theorem coupled_law (hρ : StationarySlopes ρ) (s : ℝ≥0) :
    MeasurePreserving (coupled s) (joint hρ) ((stationaryLaw ρ).prod (clocks s)) := by
  have h := future_observation hρ (-s) (f := fun η => η (-s,0)) (measurable_pi_apply _)
    (fun η => congrArg η (clip_eq le_rfl (neg_nonpos.mpr s.coe_nonneg)))
  rw [(clock_law (-s) 0).map_eq,show duration (-s) 0 = s by simp [duration]] at h
  exact ((realSlopes_law ρ).prod (MeasurePreserving.id _)).comp h

theorem evolved_pin (hω : Regular ω) (y : Profile) :
    evolved (realSlopes y) ω = fun i => (flow (pin y) ω i : ℝ) := by
  have h : Response.initial (realSlopes y) = fun i => (pin y i : ℝ) := funext (walk_realSlopes y)
  rw [evolved,h,evolution_cast _ hω]

def Start (s : ℝ≥0) (D : ℝ) (i : ℤ) (p : Heights × Slice) :=
  ∃ j : ℤ, |(j:ℝ)| ≤ D*spatialWidth s ∧
    IsOffer (Response.initial p.1) (evolved p.1 p.2) (reverse p.2) 0 i j

theorem start_of_escape (hρ : StationarySlopes ρ) (hs : 0 < s) (hi : |(i:ℝ)| ≤ spatialWidth s)
    (hp : 0 < p) (hu : 1 ≤ u) :
    ∀ᵐ z ∂joint hρ, z ∉ escape s i (A*u^p) →
      Start s ((1+A*maxSpeed)*u^p) i (coupled s z) := by
  have ha := neg_nonpos.mpr s.coe_nonneg
  filter_upwards [maximizing_exists hρ ha,H_step hρ ha,noise_regular hρ (-s) 0] with z h hz hω he
  obtain ⟨j,hj⟩ := h i
  have hb := escape_radius he hs hj
  obtain ⟨k,hk,hj⟩ := hj
  refine ⟨j,?_,k,hk,?_⟩
  · linarith only [hi,hb,abs_sub_abs_le_abs_sub (j:ℝ) i,
      mul_le_mul_of_nonneg_right (one_le_rpow hu hp.le) (spatialWidth_pos hs).le]
  change evolved (realSlopes (state (-s) z)) (noise z (-s,0)) i =
    walk j (realSlopes (state (-s) z)) + k - 0
  rw [evolved_pin hω,walk_realSlopes,pinned]
  linarith only [hz j i,hj]

theorem starts (hρ : StationarySlopes ρ) :
    ∃ A p : ℝ, 1 ≤ A ∧ 0 < p ∧ ∀ s : ℝ≥0, 1 ≤ s → ∀ u : ℝ, 1 ≤ u →
      ∀ i : ℤ, |(i:ℝ)| ≤ spatialWidth s →
        Except (joint hρ) (A*exp (-u)) (fun z => Start s (A*u^p) i (coupled s z)) := by
  obtain ⟨A,p,hA,hp,h⟩ :=
    optimizer_tail hρ angular_contraction Centered.tail beta_growth superlinear_loss
  have hv := maxSpeed_pos
  let D := max A (1+A*maxSpeed)
  have hD : 1+A*maxSpeed ≤ D := le_max_right _ _
  refine ⟨D,p,by nlinarith,hp,?_⟩
  intro s hs u hu i hi
  have hu' := zero_lt_one.trans_le hu
  have hs' := zero_lt_one.trans_le hs
  have he : Except (joint hρ) (A*exp (-u)) (fun z => z ∉ escape s i (A*u^p)) := by
    simpa [Comparison.Endpoint.Except] using h s hs i u hu
  apply (he.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)).eventually
  filter_upwards [start_of_escape hρ hs' hi hp hu] with z hz he
  obtain ⟨j,hj,hj'⟩ := hz he
  exact ⟨j,hj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD
    (rpow_pos_of_pos hu' _).le) (spatialWidth_pos hs').le),hj'⟩

end
end KPZ.Mixing
