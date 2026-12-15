module

public import KPZ.Slabs.Window

@[expose] public section

namespace KPZ.Slabs

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open Fields Calibration Intervals Geodesics Intrinsic KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

variable (f : BoundedContinuousFunction ℝ ℝ) {x y z : ℝ}

def upper (f : BoundedContinuousFunction ℝ ℝ) (p : ℝ × ℝ) : ℝ :=
  sSup ((fun a : ℝ => f ((1-a)*p.1+a*p.2)) '' Icc 0 1)

@[fun_prop] theorem continuous_upper : Continuous (upper f) := by
  refine IsCompact.continuous_sSup
    (f:=fun p : ℝ × ℝ => fun a : ℝ => f ((1-a)*p.1+a*p.2)) isCompact_Icc ?_
  exact f.continuous.comp (by fun_prop)

theorem upper_le (p : ℝ × ℝ) : upper f p ≤ ‖f‖ := by
  refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨a,_,rfl⟩
  exact (le_abs_self _).trans (f.norm_coe_le_norm _)

theorem le_upper (p : ℝ × ℝ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    f ((1-a)*p.1+a*p.2) ≤ upper f p := by
  have hc : Continuous (fun a : ℝ => f ((1-a)*p.1+a*p.2)) := f.continuous.comp (by fun_prop)
  exact le_csSup (isCompact_Icc.image hc).bddAbove ⟨a,ha,rfl⟩

theorem upper_norm (p : ℝ × ℝ) : ‖upper f p‖ ≤ ‖f‖ := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨(neg_le_of_abs_le (f.norm_coe_le_norm _)).trans
    (le_upper f p (left_mem_Icc.mpr zero_le_one)), upper_le f p⟩

theorem upper_bounds (hx : x ≤ z) (hy : z ≤ y) : f z ≤ upper f (x,y) := by
  rcases (hx.trans hy).eq_or_lt with h|h
  · simpa [hx.antisymm (hy.trans h.ge)] using le_upper f (x,y) (left_mem_Icc.mpr zero_le_one)
  let a := (z-x)/(y-x)
  have ha : a ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (by linarith)⟩
  have he : (1-a)*x+a*y = z := by
    unfold a
    field_simp
    ring
  exact he ▸ le_upper f (x,y) ha

@[simp] theorem upper_diag (x : ℝ) : upper f (x,x) = f x := by
  apply le_antisymm _ (upper_bounds f le_rfl le_rfl)
  refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨a,_,rfl⟩
  simp [show (1-a)*x+a*x=x by ring]

end
end KPZ.Slabs
