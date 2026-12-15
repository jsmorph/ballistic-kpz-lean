module

public import KPZ.SelectedPaths.Arms.System

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower Sharp

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω η : Inputs} {g : Grid}
  {i j k t : ℤ} {u v w : Vertex} {q A B h ζ δ ε : ℝ}
  {d e : Wall g} {p : List Vertex}
  {a b : End g}
  {H L h₀ : ℕ} {x : Point}

open Panels

open ProbabilityTheory

def sumCost (g : Grid) (c : Setup) (J h H : ℕ) (A B : ℝ) (x : Point) (ω : Inputs) :=
  ∑ i ∈ columns g H x, average g c J h i x.2 A B ω

theorem sumCost_lower (hg : FrameAt g c) (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 < ζ)
    (hu : 4*ζ ≤ mixedMean g c A B) (hh : Room J h₀ ζ)
    (hH : H = (m+1)*h₀) (x : Point) :
    2*ζ*H ≤ ∫ ω, sumCost g c J h₀ H A B x ω ∂inputs c.Λ := by
  classical
  have h₁ : 40 ≤ H := by
    have := hh.1
    exact le_trans (by omega : 40 ≤ h₀) (hH.symm ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos m))
  have he (i : ℤ) :
      4*ζ - (if boundary g J h₀ i x.2 then (4*ζ+208000000) else 0) ≤
        ∫ ω, average g c J h₀ i x.2 A B ω ∂inputs c.Λ := by
    split
    · linarith only [average_boundary hg ha hb J h₀ i x.2]
    next h =>
      rw [sub_zero,average_bulk hg ha hb h]
      exact hu
  unfold sumCost
  rw [integral_finsetSum _ (fun i _ => (Realize.square_mem
    (average_measurable _ _ _ _ _ _ _ _) (average_abs ha hb _ _ _ _ _ _)).integrable
      (by norm_num))]
  apply le_trans _ (Finset.sum_le_sum (fun i _ => he i))
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  have h₂ : ((windows g J h₀ H x).card:ℝ)*(4*ζ+208000000) ≤ 2*ζ*H := by
    apply (mul_le_mul_of_nonneg_right (windows_card hh.1 hH _ _) (by positivity)).trans
    rw [mul_assoc, hH,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left hh.2 (show (0:ℝ) ≤ m+1 by positivity)]
  unfold windows at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_right (columns_size g h₁ x).1 hz.le]

theorem sumCost_variance (hg : FrameAt g c) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hH : 40 ≤ H) (J h : ℕ) (x : Point) :
    MemLp (sumCost g c J h H A B x) 2 (inputs c.Λ) ∧
    Var[sumCost g c J h H A B x; inputs c.Λ] ≤ H*(6003*(A+B)^2) := by
  let F (i : ℤ) := average g c J h i x.2 A B
  have hm (i) : Measurable (F i) := average_measurable _ _ _ _ _ _ _ _
  have hF (i) : MemLp (F i) 2 (inputs c.Λ) :=
    Realize.square_mem (hm i) (average_abs ha hb _ _ _ _ _ _)
  have hv (i) : Var[F i; inputs c.Λ] ≤ (A+B)^2 :=
    Realize.variance_bound (hm i) (average_abs ha hb _ _ _ _ _ _)
  have hi {i j : ℤ} (hd : 1000 < |i-j|) : IndepFun (F i) (F j) (inputs c.Λ) :=
    (average_uses hg J h i x.2 A B).independent (average_uses hg J h j x.2 A B)
      (hm i) (hm j) (near_disjoint _ _ _ hd) _
  refine ⟨memLp_finsetSum _ (fun i _ => hF i),?_⟩
  refine (row_variance hF hv (fun _ _ => hi) (columns g H x)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (columns_size g hH x).2 (sq_nonneg (A+B))]

def flag (g : Grid) (c : Setup) (J h H : ℕ) (A B ζ : ℝ) (x : Point) (ω : Inputs) :=
  sumCost g c J h H A B x ω < ζ*H

theorem flag_measurable (g : Grid) (c : Setup) (J h H : ℕ) (A B ζ : ℝ) (x : Point) :
    MeasurableSet {ω | flag g c J h H A B ζ x ω} :=
  measurableSet_lt (Finset.measurable_fun_sum _ fun _ _ =>
    average_measurable _ _ _ _ _ _ _ _) measurable_const

theorem flag_range (hg : FrameAt g c) (hH : 40 ≤ H) (J h : ℕ) (A B ζ : ℝ) :
    Lattice.RangeBound (inputs c.Λ) (fun x ω => Panels.bit (flag g c J h H A B ζ x ω))
      (diameter g) := by
  refine bit_range (flag_measurable _ _ _ _ _ _ _ _) ?_ (fun _ _ =>
    district_disjoint g c hH) _
  intro x ω η he
  unfold flag sumCost
  congr 1
  refine Finset.sum_congr rfl fun i hi => average_uses hg J h i x.2 A B ω η ?_
  intro w hw
  apply he
  refine ⟨?_,hw.2⟩
  rw [abs_le]
  constructor <;> linarith only [columns_time hi,abs_le.mp hw.1,Nat.cast_nonneg (α := ℝ) H]

theorem flag_prob {p : ℝ} (hg : FrameAt g c) (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 < ζ)
    (hu : 4*ζ ≤ mixedMean g c A B) (hh : Room J h₀ ζ)
    (hH : H = (m+1)*h₀) (h₁ : 40 ≤ H) (hp : 0 < p)
    (hb' : 6003*(A+B)^2/(p*ζ^2) ≤ H) (x : Point) :
    (inputs c.Λ).real {ω | flag g c J h₀ H A B ζ x ω} ≤ p := by
  have hn : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  obtain ⟨hm,hv⟩ := sumCost_variance hg ha hb h₁ J h₀ x
  apply le_trans _ ((Realize.chebyshev hm (mul_pos hz hn)).trans ?_)
  · refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
    change ζ*H ≤ |_-_|
    apply le_trans _ (neg_le_abs _)
    change sumCost g c J h₀ H A B x ω < ζ*H at hω
    linarith only [hω,sumCost_lower hg ha hb hz hu hh hH x]
  rw [div_le_iff₀ (by positivity)]
  linarith only [hv,mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hb') hn.le]

end
end KPZ.SelectedPaths.Arms
