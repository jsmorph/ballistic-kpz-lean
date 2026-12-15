module

public import KPZ.Response.CoarseTests

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Coarse

open Band

open Calibration
open scoped ENNReal

variable {S : Set ℝ} {N b ξ C L : ℝ} {J P : Problem N} {U : Set Input}
    {ι : Type} {R : ι → Frame} {s : Finset ι} {t : ℝ≥0} {T : ι → Set Input}
    {D j : ℕ} {M : ℝ≥0∞}

theorem Data.charge (h : Data R (Band.cuts S) s J P U) (hr : Uniform R t)
    (hS : S.Countable) (hs : Supports R S b) (hp : Packed s R D)
    (ht : 1 ≤ (t:ℝ)) (hb : 0 ≤ b) (hb' : b ≤ t) (hc : 0 < C) (hl : 0 < L)
    (d : ∀ i, Change (R i) S b C (ξ/2) L) (hT : ∀ i, Test (R i) (T i) (ξ/2))
    (j : ℕ) {i : ι} (hi : i ∈ s) :
    let E := screened R (Band.cuts S) (C*beta t) J P (together d T)
    let E' := screened R (Band.cuts S) ((L+6*C)*beta t) J P T
    let O := outputs R b (C*beta t) J P
    (∫⁻ y in U ∩ E i, count s E y ^ j ∂law) ≤
      2*ENNReal.ofReal L * ∫⁻ y in U ∩ O i, (D+count s E' y)^j ∂law := by
  intro E E' O
  have he := screened_measurable hS (test_together hr hb' d hT) (C*beta t) J P
  have hm : Measurable (count s E') :=
    measurable_count (fun _ _ => screened_measurable hS hT _ _ _ _)
  apply (d i).add.charge (d i).density (d i).measurable (h.measurable.inter (he i))
    (h.measurable.inter (output_measurable _ _ _ _)) (fun _ hy => hy.2.2.1) _ _
    (by fun_prop)
  have hf := hr.trim hb hb' hs (h.ready i hi)
  filter_upwards [Change.success (d i) hS hb hc,Change.outputs_valid (d i) h.left,
    Change.outputs_valid (d i) h.right] with p h₁ h₂ h₃ hy hg
  have ha := h₁ hg
  rw [congrArg beta (hr.time i)] at ha
  have h₄ := Change.exterior (d i) (hr.width hb' i) p
  have h₅ := trim_event (hr.width hb' i) hy.2.1
  refine ⟨⟨(h.outside i hi h₄).mp hy.1,ha.output hf h₅ h₂.1 h₂.2 h₃.1 h₃.2⟩,
    ENNReal.pow_le_pow_left (hp.retained hi h.ready (fun j _ => hr.same i j)
      (by rwa [hr.time]) (fun j _ => hT j) (fun _ _ => Set.inter_subset_right) h₄ ?_)⟩
  intro k _ hk
  refine ha.retain hf h₅ h₂.1 h₂.2 h₃.1 h₃.2 ?_ hk
  have hd := (d i).size
  rw [congrArg beta (hr.time i)] at hd
  nlinarith [beta_pos t]

def moment (s : Finset ι) (U : Set Input) (E : ι → Set Input) (j : ℕ) :=
  ∫⁻ y in U, count s E y ^ j ∂law

def stepConstant (D j : ℕ) (L : ℝ) (M : ℝ≥0∞) :=
  2*ENNReal.ofReal L * ((D:ℝ≥0∞) * (D+1:ℝ≥0∞)^j) * (1+M)

theorem Data.step (h : Data R (Band.cuts S) s J P U) (hr : Uniform R t)
    (hS : S.Countable) (hs : Supports R S b) (hp : Packed s R D)
    (ht : 1 ≤ (t:ℝ)) (hb : 0 ≤ b) (hb' : b ≤ t) (hc : 0 < C) (hl : 0 < L)
    (d : ∀ i, Change (R i) S b C (ξ/2) L) (hT : ∀ i, Test (R i) (T i) (ξ/2))
    (hm : moment s U (screened R (Band.cuts S) ((L+6*C)*beta t) J P T) j ≤ M * law U) :
    moment s U (screened R (Band.cuts S) (C*beta t) J P (together d T)) (j+1) ≤
      stepConstant D j L M * law U := by
  apply count_step (F := outputs R b (C*beta t) J P)
    (fun _ _ => screened_measurable hS (test_together hr hb' d hT) _ _ _ _)
    (fun _ _ => output_measurable _ _ _ _)
    (fun _ _ => screened_measurable hS hT _ _ _ _) ?_
    (fun _ hi => h.charge hr hS hs hp ht hb hb' hc hl d hT j hi) hm
  filter_upwards [sound hS] with y hy
  exact hp.outputs_bound (fun i hi => hr.trim hb hb' hs (h.ready i hi))
    (fun i _ k _ => hr.same i k) hy _ _ _

end Coarse

end Coordinates

end Response

end
end KPZ
