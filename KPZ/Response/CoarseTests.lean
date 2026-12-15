module

public import KPZ.Response.CoarseFrame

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

variable {S : Set ℝ} {N b ξ C L : ℝ} {F : Frame} {J : Problem N} {U : Set Input}
    {ι : Type} {R : ι → Frame} {s : Finset ι} {t : ℝ≥0} {T : ι → Set Input}

structure Uniform (R : ι → Frame) (t : ℝ≥0) : Prop where
  time : ∀ i, (R i).t = t
  full : ∀ i, (R i).v = (R i).u + t

def Supports (R : ι → Frame) (S : Set ℝ) (b : ℝ) :=
  ∀ i, (R i).u+b ∈ Band.cuts S ∧ Band.grid (R i).u ((R i).u+b) ⊆ Band.cuts S

abbrev Change (F : Frame) (S : Set ℝ) (b C ξ L : ℝ) :=
  Band.Change F.t F.u (F.u+b) F.c (Band.cuts S) (100*C) ξ L

theorem Uniform.width (h : Uniform R t) (hb : b ≤ t) (i : ι) :
    (R i).u+b ≤ (R i).v := by rw [h.full]; gcongr

theorem Uniform.same (h : Uniform R t) (i j : ι) : (R i).t = (R j).t :=
  (h.time i).trans (h.time j).symm

theorem Uniform.trim (h : Uniform R t) (hb : 0 ≤ b) (ht : b ≤ t) (hs : Supports R S b)
    {i : ι} (hf : (R i).Ready (Band.cuts S) N) :
    ((R i).trim b).Ready (Band.cuts S) N :=
  hf.trim hb (h.width ht _) (hs i).1 (hs i).2

namespace Change

variable (d : Change F S b C ξ L)

def passes := d.add.passes d.good

theorem valid (hv : F.u+b ≤ F.v) : Test F (passes d) ξ :=
  ⟨d.add.passes_measurable d.measurable,d.localTest.mono (Frame.trim_tiles hv),d.test⟩

theorem exterior (hv : F.u+b ≤ F.v) (p : Input × Noise) :
    Set.EqOn p.1 (d.add.act p) F.tilesᶜ := by
  intro x hx
  exact d.add.support p.1 p.2 (show x ∉ rectangle F.u (F.u+b) (Band.inner F.t F.c) from
    fun hh => hx (Frame.trim_tiles hv (rect_mono (inner_subset _ _) hh)))

theorem success (hS : S.Countable) (hb : 0 ≤ b) (hc : 0 < C) :
    ∀ᵐ p ∂law.prod noiseLaw, d.add.act p ∈ d.good →
      Success (F.trim b) (Band.cuts S) (C*beta F.t) d.H d.L p.1 (d.add.act p) := by
  filter_upwards [edit (le_add_of_nonneg_right hb) hS d.add] with p hp h
  obtain ⟨h₁,h₂,h₃⟩ := d.output h
  have ht : 200*(C*beta F.t) ≤ d.H := by
    convert d.threshold using 1
    ring
  refine ⟨hp,mul_pos hc (beta_pos _),ht,d.feasible,h₁,h₂,?_⟩
  rw [← mul_assoc]
  exact h₃

theorem outputs_valid (hJ : ∀ᵐ y ∂law, J.Valid y) :
    ∀ᵐ p ∂law.prod noiseLaw, J.Valid p.1 ∧ J.Valid (d.add.act p) := by
  have hf : MeasurePreserving Prod.fst (law.prod noiseLaw) law := measurePreserving_fst
  exact (hf.quasiMeasurePreserving.ae hJ).and
    (d.add.localLaw.quasiMeasurePreserving.ae (cond_absolutelyContinuous.ae_le hJ))

end Change

def together (d : ∀ i, Change (R i) S b C ξ L) (T : ι → Set Input) (i : ι) :=
  Change.passes (d i) ∩ T i

theorem test_together (hr : Uniform R t) (hb : b ≤ t)
    (d : ∀ i, Change (R i) S b C (ξ/2) L) (hT : ∀ i, Test (R i) (T i) (ξ/2)) (i : ι) :
    Test (R i) (together d T i) ξ :=
  (Change.valid (d i) (hr.width hb i)).inter (hT i)

theorem screened_measurable (hS : S.Countable) (hT : ∀ i, Test (R i) (T i) ξ)
    (K : ℝ) (J P : Problem N) (i : ι) :
    MeasurableSet (screened R (Band.cuts S) K J P T i) :=
  (event_measurable (cuts_countable hS) _ _ _ _).inter (hT i).measurable

structure Data (R : ι → Frame) (S : Set ℝ) (s : Finset ι)
    (J P : Problem N) (U : Set Input) : Prop where
  ready : ∀ i ∈ s, (R i).Ready S N
  left : ∀ᵐ y ∂law, J.Valid y
  right : ∀ᵐ y ∂law, P.Valid y
  measurable : MeasurableSet U
  outside : ∀ i ∈ s, Depends (R i).tilesᶜ U

end Coarse

end Coordinates

end Response

end
end KPZ
