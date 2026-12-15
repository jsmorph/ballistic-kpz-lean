module

public import KPZ.Sharp.RowVariance
public import KPZ.Sharp.Neighborhood
public import KPZ.Sharp.Columns

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower ProbabilityTheory

variable {g : Grid} {c : Setup} {H : ℕ} {A B ζ p δ : ℝ} {x y : Point}

def rowCost (g : Grid) (c : Setup) (H : ℕ) (A B : ℝ) (x : Point) (ω : Inputs) :=
  ∑ i ∈ columns g H x, field g c i x.2 A B ω

def alarm (g : Grid) (c : Setup) (H : ℕ) (A B ζ : ℝ) (x : Point) (ω : Inputs) :=
  rowCost g c H A B x ω < ζ*H

def district (g : Grid) (c : Setup) (H : ℕ) (x : Point) :=
  {w | |time c (origin w) - x.1*(H:ℝ)| ≤ H+(400:ℝ) ∧
    |ordinate g c (origin w)-x.2*g.σ| ≤ 300}

theorem alarm_measurable (g : Grid) (c : Setup) (H : ℕ) (A B ζ : ℝ) (x : Point) :
    MeasurableSet {ω | alarm g c H A B ζ x ω} :=
  measurableSet_lt (Finset.measurable_fun_sum _ (fun _ _ =>
    field_measurable _ _ _ _ _ _)) measurable_const

theorem alarm_uses (hg : FrameAt g c) (H : ℕ) (A B ζ : ℝ) (x : Point) :
    Uses (district g c H x) (alarm g c H A B ζ x) := by
  intro ω η he
  unfold alarm rowCost
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply field_uses hg
  intro w hw
  apply he
  refine ⟨?_,hw.2⟩
  rw [abs_le]
  constructor <;> linarith only [columns_time hi,abs_le.mp hw.1,Nat.cast_nonneg (α := ℝ) H]

def diameter (g : Grid) := 1000*g.rows

theorem district_disjoint (g : Grid) (c : Setup) (hH : 40 ≤ H)
    (h : diameter g < Lattice.distance x y) :
    Disjoint (district g c H x) (district g c H y) := by
  apply Set.disjoint_left.mpr
  intro w hx hy
  apply h.not_ge
  rw [distance_bounds]
  have hH' : (40:ℝ) ≤ H := by exact_mod_cast hH
  have hp : (0:ℝ) < H := by linarith
  have hd : 1000 ≤ (diameter g:ℝ) := by
    rw [diameter,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [show 1 ≤ (g.rows:ℝ) by exact_mod_cast g.rows_pos]
  constructor
  · rw [← Int.cast_le (R := ℝ),Int.cast_abs,Int.cast_sub,Int.cast_natCast,abs_le]
    constructor <;> apply le_of_mul_le_mul_right _ hp <;> linarith only [hH',mul_le_mul_of_nonneg_right hd hp.le,abs_le.mp hx.1,
      abs_le.mp hy.1]
  rw [← Int.cast_le (R := ℝ),Int.cast_abs,Int.cast_sub,Int.cast_natCast,abs_le,
    diameter,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> apply le_of_mul_le_mul_right _ g.σ_pos <;>
    linarith only [abs_le.mp hx.2,abs_le.mp hy.2,g.σ_mul]

theorem alarm_range (hg : FrameAt g c) (hH : 40 ≤ H) (A B ζ : ℝ) :
    Lattice.RangeBound (inputs c.Λ) (fun x ω => bit (alarm g c H A B ζ x ω)) (diameter g) :=
  bit_range (alarm_measurable _ _ _ _ _ _) (alarm_uses hg _ _ _ _)
    (fun _ _ => district_disjoint _ _ hH) _

theorem rowCost_variance (hg : FrameAt g c) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hH : 40 ≤ H) (x : Point) :
    MemLp (rowCost g c H A B x) 2 (inputs c.Λ) ∧
    Var[rowCost g c H A B x; inputs c.Λ] ≤ H*(6003*(A+B)^2) := by
  let F (i : ℤ) := field g c i x.2 A B
  have hm (i) : MemLp (F i) 2 (inputs c.Λ) :=
    Realize.square_mem (field_measurable _ _ _ _ _ _) (field_abs ha hb _ _ _ _)
  have hv (i) : Var[F i; inputs c.Λ] ≤ (A+B)^2 :=
    Realize.variance_bound (field_measurable _ _ _ _ _ _) (field_abs ha hb _ _ _ _)
  refine ⟨memLp_finsetSum _ (fun i _ => hm i),?_⟩
  refine (row_variance hm hv (fun _ _ => field_indep hg _ _ _) (columns g H x)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (columns_size g hH x).2 (sq_nonneg (A+B))]

theorem alarm_prob (hg : FrameAt g c) (ha : 0 ≤ A) (hb : 0 ≤ B) (hζ : 0 < ζ)
    (hμ : 2*ζ ≤ mean g c A B) (hH : 40 ≤ H) (hp : 0 < p)
    (hb' : 6003*(A+B)^2/(p*ζ^2) ≤ H) (x : Point) :
    (inputs c.Λ).real {ω | alarm g c H A B ζ x ω} ≤ p := by
  have hn : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hu : ∫ ω, rowCost g c H A B x ω ∂inputs c.Λ =
      (columns g H x).card * mean g c A B := by
    unfold rowCost
    rw [integral_finsetSum _ (fun _ _ => (Realize.square_mem
      (field_measurable _ _ _ _ _ _) (field_abs ha hb _ _ _ _)).integrable (by norm_num))]
    simp_rw [field_mean ha hb]
    rw [Finset.sum_const,nsmul_eq_mul]
  obtain ⟨hm,hv⟩ := rowCost_variance hg ha hb hH x
  apply le_trans _ ((Realize.chebyshev hm (mul_pos hζ hn)).trans ?_)
  · refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
    change ζ*H ≤ |_-_|
    apply le_trans _ (neg_le_abs _)
    rw [hu]
    change rowCost g c H A B x ω < ζ*H at hω
    linarith only [hω,mul_le_mul (columns_size g hH x).1 hμ (by positivity) (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  linarith only [hv,mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hb') hn.le]

end
end KPZ.Sharp
