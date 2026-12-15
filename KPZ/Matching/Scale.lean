module

public import KPZ.Matching.Range

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

/-- B bounds the sites of prescribed crossings.  F bounds the costs used
at those sites.  P and Q allow for the intervening paths and the paths
joining perturbed endpoints.  D is the radius of the common cylinder. -/
structure Scale where
  μ : Modulus
  r : ℝ≥0
  S : Set ℝ
  pos : 0 < r
  cuts : ∀ q : ℚ, (q:ℝ)*r ∈ S
  ξ : ℝ
  ξ' : ℝ
  w₀ : ℝ
  h : ℝ
  e : ℝ
  τ : ℝ
  t : ℝ
  s : ℝ
  ξ_pos : 0 < ξ'
  ξ_le : ξ' ≤ ξ
  ξ_small : ξ ≤ 1
  gate_pos : 0 < w₀
  gate_small : w₀ ≤ 1/4
  tiny : 0 < τ
  window : τ ≤ h
  small : h ≤ e
  fine : e ≤ s
  short : s ≤ t
  near : 1000*t ≤ ξ'
  close : 1000*t ≤ w₀
  height : h*r ∈ S
  neg_height : -(h*r) ∈ S
  score : 1 ≤ τ*beta r
  width : 1 ≤ τ*spatialWidth r

namespace Scale

variable (T : Scale)

abbrev W := spatialWidth T.r
abbrev Z := beta T.r
def M := T.μ.C 1
def B := 4*T.M+2
def F := T.μ.C T.B
def P := 500*T.F
def G := T.μ.C T.P
def Q := 500*T.G
def D := T.μ.C T.Q+1
def K := T.D+2
def L := T.μ.C T.K
def H := 500*T.L
def z := T.ξ/1000
def δ := T.μ.δ T.Q T.z
abbrev gate := T.h*T.r

theorem Z_pos : 0 < T.Z := beta_pos _
theorem W_pos : 0 < T.W := spatialWidth_pos T.pos
theorem real_pos : 0 < (T.r:ℝ) := NNReal.coe_pos.mpr T.pos
theorem M_le : 2 ≤ T.M := by unfold M; linarith only [T.μ.large le_rfl]
theorem B_ge : 1 ≤ T.B := by unfold B; linarith only [T.M_le]
theorem F_ge : T.B+1 ≤ T.F := T.μ.large T.B_ge
theorem F_pos : 0 < T.F := by linarith only [T.B_ge,T.F_ge]
theorem P_ge : T.F ≤ T.P := by unfold P; linarith only [T.F_pos]
theorem P_one : 1 ≤ T.P := by linarith only [T.B_ge,T.F_ge,T.P_ge]
theorem G_ge : T.P+1 ≤ T.G := T.μ.large T.P_one
theorem Q_ge : T.G ≤ T.Q := by unfold Q; linarith only [T.G_ge,T.P_one]
theorem chain : T.B ≤ T.P := by linarith only [T.F_ge,T.P_ge]
theorem chain' : T.P ≤ T.Q := by linarith only [T.G_ge,T.Q_ge]
theorem Q_one : 1 ≤ T.Q := T.P_one.trans T.chain'
theorem D_ge : T.Q+2 ≤ T.D := by unfold D; linarith only [T.μ.large T.Q_one]
theorem K_ge : T.D ≤ T.K := by unfold K; linarith only
theorem Q_le : T.Q ≤ T.K := by linarith only [T.D_ge,T.K_ge]
theorem D_one : 1 ≤ T.D := by linarith only [T.Q_one,T.D_ge]
theorem K_one : 1 ≤ T.K := T.D_one.trans T.K_ge
theorem L_ge : T.K+1 ≤ T.L := T.μ.large T.K_one
theorem L_pos : 0 < T.L := by linarith only [T.L_ge,T.K_one]
theorem H_ge : T.L ≤ T.H := by unfold H; linarith only [T.L_pos]
theorem M_B : T.M ≤ T.B := by unfold B; linarith only [T.M_le]
theorem B_Q : T.B ≤ T.Q := T.chain.trans T.chain'
theorem B_D : T.B ≤ T.D := by linarith only [T.B_Q,T.D_ge]
theorem B_K : T.B ≤ T.K := T.B_Q.trans T.Q_le
theorem P_K : T.P ≤ T.K := T.chain'.trans T.Q_le
theorem M_D : T.M ≤ T.D := T.M_B.trans T.B_D

theorem τ_e : T.τ ≤ T.e := T.window.trans T.small
theorem τ_s : T.τ ≤ T.s := T.τ_e.trans T.fine
theorem τ_t : T.τ ≤ T.t := T.τ_s.trans T.short
theorem h_pos : 0 < T.h := T.tiny.trans_le T.window
theorem e_pos : 0 < T.e := T.tiny.trans_le T.τ_e
theorem s_pos : 0 < T.s := T.tiny.trans_le T.τ_s
theorem t_pos : 0 < T.t := T.tiny.trans_le T.τ_t
theorem t_z : T.t ≤ T.z := by unfold z; linarith only [T.near,T.ξ_le]
theorem z_pos : 0 < T.z := T.t_pos.trans_le T.t_z
theorem z_le : T.z ≤ 1/1000 := by unfold z; linarith only [T.ξ_small]
theorem z_one : T.z ≤ 1 := by linarith only [T.z_le]
theorem t_one : T.t ≤ 1 := T.t_z.trans T.z_one
theorem s_one : T.s ≤ 1 := T.short.trans T.t_one
theorem e_one : T.e ≤ 1 := T.fine.trans T.s_one
theorem τ_one : T.τ ≤ 1 := T.τ_e.trans T.e_one
theorem τ_ξ : T.τ ≤ T.ξ' := by linarith only [T.near,T.τ_t,T.t_pos]
theorem δ_pos : 0 < T.δ := T.μ.positive T.Q_one T.z_pos T.z_one
theorem δ_le : T.δ ≤ 1 := by unfold δ; linarith only [T.μ.small T.Q_one T.z_pos T.z_one]
theorem wide : 1 ≤ T.W :=
  T.width.trans (mul_le_of_le_one_left T.W_pos.le T.τ_one)
theorem e_le : T.e ≤ 1/1000 := T.fine.trans (T.short.trans (T.t_z.trans T.z_le))
theorem gate_pos' : 0 < T.gate := mul_pos T.h_pos T.real_pos
theorem gate_le : T.gate ≤ (T.r:ℝ)/1000 := by
  linarith only [mul_le_mul_of_nonneg_right (T.small.trans T.e_le) T.real_pos.le]
theorem zero : 0 ∈ T.S := by simpa using T.cuts 0

structure Fine : Prop where
  gap : 20*T.e ≤ T.δ
  gateway : 8*T.w₀ ≤ T.δ
  transfer : 16*T.s ≤ T.δ
  move : 16*T.s ≤ T.μ.δ T.Q T.t
  motion : 4*T.e ≤ T.μ.δ T.Q T.s
  smooth : 4*T.e ≤ T.μ.δ 1 T.s

theorem m8 : -8*(T.r:ℝ) ∈ T.S := by
  convert T.cuts (-8) using 1
  norm_num

theorem m3 : -3*(T.r:ℝ) ∈ T.S := by
  convert T.cuts (-3) using 1
  norm_num

theorem m2 : -2*(T.r:ℝ) ∈ T.S := by
  convert T.cuts (-2) using 1
  norm_num

theorem m1 : -(T.r:ℝ) ∈ T.S := by
  convert T.cuts (-1) using 1
  norm_num

theorem mHalf : -(T.r:ℝ)/2 ∈ T.S := by
  convert T.cuts (-1/2) using 1
  norm_num
  ring

theorem mThree : -3*(T.r:ℝ)/8 ∈ T.S := by
  convert T.cuts (-3/8) using 1
  norm_num
  ring

theorem mFourth : -(T.r:ℝ)/4 ∈ T.S := by
  convert T.cuts (-1/4) using 1
  norm_num
  ring

theorem mEighth : -(T.r:ℝ)/8 ∈ T.S := by
  convert T.cuts (-1/8) using 1
  norm_num
  ring

theorem pEighth : (T.r:ℝ)/8 ∈ T.S := by
  convert T.cuts (1/8) using 1
  norm_num
  ring

theorem pFourth : (T.r:ℝ)/4 ∈ T.S := by
  convert T.cuts (1/4) using 1
  norm_num
  ring

theorem pThree : 3*(T.r:ℝ)/8 ∈ T.S := by
  convert T.cuts (3/8) using 1
  norm_num
  ring

theorem pHalf : (T.r:ℝ)/2 ∈ T.S := by
  convert T.cuts (1/2) using 1
  norm_num
  ring

theorem p1 : (T.r:ℝ) ∈ T.S := by
  convert T.cuts (1) using 1
  norm_num

theorem p2 : 2*(T.r:ℝ) ∈ T.S := by
  convert T.cuts (2) using 1
  norm_num

theorem p3 : 3*(T.r:ℝ) ∈ T.S := by
  convert T.cuts (3) using 1
  norm_num

theorem p8 : 8*(T.r:ℝ) ∈ T.S := by
  convert T.cuts (8) using 1
  norm_num

end Scale

end
end KPZ.Matching
