module

public import KPZ.Geodesics.Free.Coercivity

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

namespace Free

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}
  {ι : Type*} {l₀ : Filter ι} {X : ι → Model K B R C p r L}
  {η E : ℝ}

theorem Coercive.attained (h : Coercive η F) (hη : 0 < η) (hst : s < t) (x : ℝ) :
    ∃ y, ∀ z, fieldAt F s t hst x z ≤ fieldAt F s t hst x y := by
  obtain ⟨K,hK⟩ := (interiors hst x x).exists
  obtain ⟨c,hc,R,hR⟩ := h K hK.size
  have ht : Continuous (fieldAt F s t hst x) := by
    unfold fieldAt
    fun_prop
  apply ht.exists_forall_ge_of_isBounded x
  apply (Metric.isBounded_closedBall (x := x) (r := max 1 ((R-fieldAt F s t hst x x)/c))).subset
  intro y hy
  rw [Metric.mem_closedBall,Real.dist_eq]
  rcases le_or_gt |y-x| 1 with hl|hl
  · exact le_max_of_le_left hl
  apply le_max_of_le_right
  rw [le_div_iff₀ hc]
  have h₁ := Real.rpow_le_rpow_of_exponent_le hl.le (by linarith : 1 ≤ 1+η)
  rw [Real.rpow_one] at h₁
  change fieldAt F s t hst x x ≤ fieldAt F s t hst x y at hy
  linarith only [hR hK y,hy,mul_le_mul_of_nonneg_left h₁ hc.le]

theorem Coercive.free_geodesic (h : Coercive η F) (hη : 0 < η)
    (hg : Geometry F) (hst : s < t) (x : ℝ) :
    ∃ y γ, Geodesic F s t x y γ ∧ ∀ z, fieldAt F s t hst x z ≤ fieldAt F s t hst x y := by
  obtain ⟨y,hy⟩ := h.attained hη hst x
  obtain ⟨γ,hγ⟩ := hg.paths s t hst x y
  exact ⟨y,γ,hγ,hy⟩

def terminal (F : Passage) (y : ℝ) := fieldAt F 0 1 zero_lt_one 0 y

def window (m : ℕ) (F : Passage) := sSup (terminal F '' Icc (-(m:ℝ)) m)

def maximum (F : Passage) := ⨆ m : ℕ, window m F

@[fun_prop] theorem continuous_terminal (F : Passage) : Continuous (terminal F) := by
  unfold terminal fieldAt
  fun_prop

@[fun_prop] theorem continuous_window (m : ℕ) : Continuous (window m) := by
  refine IsCompact.continuous_sSup (f := terminal) isCompact_Icc ?_
  change Continuous (fun z : Passage × ℝ => z.1 ⟨(0,0,z.2,1),zero_lt_one⟩)
  exact continuous_fst.eval (by fun_prop)

@[fun_prop] theorem measurable_maximum : Measurable maximum :=
  Measurable.iSup fun m => (continuous_window m).measurable

theorem window_le (h : ∀ y : ℝ, terminal F y ≤ a) (m : ℕ) : window m F ≤ a := by
  apply csSup_le
  · exact (nonempty_Icc.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])).image _
  rintro _ ⟨y,_,rfl⟩
  exact h y

theorem window_eq (h : ∀ y : ℝ, terminal F y ≤ a) (hx : terminal F x = a)
    {m : ℕ} (hm : |x| ≤ m) : window m F = a := by
  refine IsGreatest.csSup_eq ⟨⟨x,abs_le.mp hm,hx⟩,?_⟩
  rintro _ ⟨y,_,rfl⟩
  exact h y

theorem maximum_eq (h : ∀ y : ℝ, terminal F y ≤ a) (hx : terminal F x = a) :
    maximum F = a := by
  obtain ⟨m,hm⟩ := exists_nat_ge |x|
  refine IsGreatest.csSup_eq ⟨⟨m,window_eq h hx hm⟩,?_⟩
  rintro _ ⟨k,rfl⟩
  exact window_le h k

theorem Coercive.maximum (h : Coercive η F) (hη : 0 < η) :
    IsGreatest (range (terminal F)) (Free.maximum F) := by
  obtain ⟨y,hy⟩ := h.attained hη zero_lt_one 0
  rw [maximum_eq hy (x := y) rfl]
  refine ⟨⟨y,rfl⟩,?_⟩
  rintro _ ⟨z,rfl⟩
  exact hy z

theorem Coercive.windows (h : Coercive η F) (hη : 0 < η) :
    ∀ᶠ m in atTop, window m F = Free.maximum F := by
  obtain ⟨⟨x,hx⟩,hu⟩ := h.maximum hη
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |x|] with m hm
  exact window_eq (fun y => hu ⟨y,rfl⟩) hx hm

end Free

end
end KPZ.Geodesics
