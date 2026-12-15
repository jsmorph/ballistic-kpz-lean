module

public import KPZ.Slabs.Window

@[expose] public section

namespace KPZ.Slabs

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open Fields Calibration Intervals Geodesics Intrinsic KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

variable {t u : Time} {F : Passage} {η : ℝ} {ν : FieldLaw} {n k : ℕ}
  {r : ℕ → ℝ≥0} {T : ℝ≥0}

def index (x : ℝ≥0) := ⌊(x:ℝ)⌋₊

def cut (t : Time) (b : ℕ) (x : ℝ≥0) := ⌊t.val*x⌋₊+b

def time (t : Time) (b : ℕ) (x : ℝ≥0) : Time :=
  if h : 0 < (cut t b x : ℝ)/(index x:ℝ) then ⟨_,h⟩ else t

def factor (x : ℝ≥0) := beta (index x) / beta x

def margin (x : ℝ≥0) := speed / beta x

theorem index_large : Tendsto index atTop atTop :=
  tendsto_nat_floor_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)

theorem cut_large (t : Time) (b : ℕ) : Tendsto (cut t b) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_right _ b)
    (tendsto_nat_floor_atTop.comp ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop t.2))

theorem time_eq (t : Time) (b : ℕ) :
    ∀ᶠ x in atTop, (time t b x).val = (cut t b x : ℝ)/index x := by
  filter_upwards [index_large.eventually_gt_atTop 0,(cut_large t b).eventually_gt_atTop 0]
    with x hn hk
  simp [time,show 0 < (cut t b x : ℝ)/index x by positivity]

theorem time_limit (t : Time) (b : ℕ) : Tendsto (time t b) atTop (𝓝 t) := by
  have hc : Tendsto (fun x : ℝ≥0 => (x:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have ht := ((tendsto_nat_floor_mul_div_atTop (le_of_lt t.2)).comp hc).add
    (tendsto_const_nhds (x:=(b:ℝ)) |>.div_atTop hc)
  rw [add_zero] at ht
  have hh := ht.div (tendsto_nat_floor_div_atTop.comp hc) one_ne_zero
  rw [div_one] at hh
  apply tendsto_subtype_rng.mpr
  refine hh.congr' ?_
  filter_upwards [time_eq t b,eventually_gt_atTop 0] with x hx h
  rw [hx]
  simp only [Pi.div_apply,Function.comp_apply,cut,index,Nat.cast_add,← add_div]
  exact div_div_div_cancel_right₀ (NNReal.coe_ne_zero.mpr h.ne') _ _

theorem index_le (x : ℝ≥0) : (index x : ℝ≥0) ≤ x := by
  rw [← NNReal.coe_le_coe,NNReal.coe_natCast]
  exact Nat.floor_le x.coe_nonneg

theorem factor_limit : Tendsto factor atTop (𝓝 1) := by
  have hc := tendsto_nat_floor_div_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds
  · filter_upwards [index_large.eventually_gt_atTop 0] with x h
    have he := beta_ratio (r:=index x) (s:=x) (by positivity)
      (index_le x)
    rw [NNReal.coe_natCast] at he
    exact he
  filter_upwards [index_large.eventually_gt_atTop 0] with x h
  apply (div_le_one (beta_pos x)).mpr
  exact beta_mono (by positivity)
    (index_le x)

theorem margin_limit : Tendsto margin atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop beta_growth.tendsto

end
end KPZ.Slabs
