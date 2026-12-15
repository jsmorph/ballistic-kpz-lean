module

public import KPZ.CurrentDerivatives.Decay
public import KPZ.CurrentDerivatives.Series

@[expose] public section

namespace KPZ.CurrentDerivatives

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ContDiff
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift ThreeJump Set
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}
  {a c d p q r s t u R L C D M K : ℝ} {i j k m n : ℕ} {x y v z : Slopes}

variable {A T : ℝ≥0}

def fullMean (σ : LineLaw) (ν : FieldLaw) (τ : Time) (m : ℕ) :=
  mean σ ν (value τ m)

namespace Bounds

variable (b : Bounds σ ν m A T)

def increments (τ : Time) (u : ℝ) (i : ℕ) :=
  finiteMean σ ν τ m (b.radius τ (u+↑(i+1))) - finiteMean σ ν τ m (b.radius τ (u+i))

private def ratio := exp (-(1:ℝ)/8)

private theorem geometric : HasSum (fun i : ℕ => ratio^i) (1-ratio)⁻¹ :=
  hasSum_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by norm_num))

private theorem geometric_pos : 0 < (1-ratio)⁻¹ :=
  inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))

theorem increment_estimate (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {τ : Time}, τ.val ≤ T → ∀ {u : ℝ}, 1 ≤ u →
      ContDiffOn ℝ k (fullMean σ ν τ m - finiteMean σ ν τ m (b.radius τ u))
        (Metric.ball 0 A) ∧
      ∀ x ∈ Metric.ball (0 : Slopes) A,
        ‖iteratedFDeriv ℝ k (fullMean σ ν τ m - finiteMean σ ν τ m (b.radius τ u)) x‖ ≤
          D * scale τ m k * exp (-u/8) := by
  choose C hC hb using b.adjacent
  refine ⟨C k * (1-ratio)⁻¹,mul_pos (hC k) geometric_pos,?_⟩
  intro τ ht u hu
  let U (j i : ℕ) := C j * scale τ m j * exp (-u/8) * ratio^i
  have h₁ (i : ℕ) : 1 ≤ u + i := hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h₂ {y : Slopes} (hy : y ∈ Metric.ball (0 : Slopes) A) : ‖y‖ ≤ A :=
    (show ‖y‖ < A by simpa [Metric.mem_ball] using hy).le
  have hs : Series (Metric.ball 0 A) (b.increments τ u) U := by
    refine ⟨fun i => (b.smooth_window ht (b.radius_pos τ (h₁ (i+1))).le).sub
      (b.smooth_window ht (b.radius_pos τ (h₁ i)).le),fun j i y hy => ?_,
      fun j => (geometric.mul_left _).summable⟩
    have h := hb j ht (h₂ hy) (h₁ i)
    rw [increments,Nat.cast_add,Nat.cast_one,← add_assoc]
    refine h.trans_eq ?_
    rw [show -(u+(i:ℝ))/8 = -u/8 + i*(-1/8) by ring,exp_add,exp_nat_mul,← mul_assoc]
    rfl
  have he (y : Slopes) (hy : y ∈ Metric.ball (0 : Slopes) A) :
      (fullMean σ ν τ m - finiteMean σ ν τ m (b.radius τ u)) y =
        ∑' i, b.increments τ u i y := by
    have hl := (hs.norms hy).of_norm.hasSum.tendsto_sum_nat
    have hh := (b.converge ht (h₂ hy) hu).sub_const
      (mean σ ν (window τ m (b.radius τ u)) y)
    refine tendsto_nhds_unique hh (hl.congr ?_)
    intro n
    simpa only [Nat.cast_zero,add_zero,finiteMean,increments,Pi.sub_apply] using
      Finset.sum_range_sub (fun i : ℕ => finiteMean σ ν τ m (b.radius τ (u+i)) y) n
  obtain ⟨hd,hg⟩ := hs.estimate Metric.isOpen_ball (convex_ball (0 : Slopes) (A:ℝ)).isPreconnected
    he k
  refine ⟨hd,fun y hy => (hg y hy).trans_eq ?_⟩
  unfold U
  rw [tsum_mul_left,geometric.tsum_eq]
  ring

theorem full_estimate (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {τ : Time}, τ.val ≤ T → ∀ {u : ℝ}, 1 ≤ u →
      ∀ {x : Slopes}, ‖x‖ < A →
        ‖iteratedFDeriv ℝ k (fullMean σ ν τ m) x -
          iteratedFDeriv ℝ k (finiteMean σ ν τ m (b.radius τ u)) x‖ ≤
            D * scale τ m k * exp (-u/8) := by
  obtain ⟨D,hD,hd⟩ := b.increment_estimate k
  refine ⟨D,hD,?_⟩
  intro τ ht u hu x hx
  have hx' : x ∈ Metric.ball (0 : Slopes) A := by simpa [Metric.mem_ball]
  have hf := (hd ht hu).1.contDiffAt (Metric.isOpen_ball.mem_nhds hx')
  have hg := ((b.smooth_window ht (b.radius_pos τ hu).le).of_le
    (show (k : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt (x := x)
  have hh := hf.add hg
  simp only [Pi.sub_apply,sub_add_cancel] at hh
  rw [← iteratedFDeriv_sub_apply hh hg]
  exact (hd ht hu).2 _ hx'

end Bounds

theorem smooth (h : Normalized σ ν) (τ : Time) (m : ℕ) :
    ContDiff ℝ ∞ (fullMean σ ν τ m) := by
  apply contDiff_infty.mpr
  intro k
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let A : ℝ≥0 := ⟨‖x‖+1,by positivity⟩
  obtain ⟨b⟩ := bounds h m A ⟨τ.val,τ.property.le⟩
  obtain ⟨_,_,hd⟩ := b.increment_estimate k
  have hx : x ∈ Metric.ball 0 (A:ℝ) := by
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_add_one _
  have ht : τ.val ≤ (⟨τ.val,τ.property.le⟩ : ℝ≥0) := le_rfl
  have hf := (hd ht (u := 1) le_rfl).1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hg := (b.smooth_window ht (b.radius_pos τ (u := 1) le_rfl).le).of_le
    (show (k : WithTop ℕ∞) ≤ ∞ by simp)
  simpa only [Pi.sub_apply,sub_add_cancel] using hf.add hg.contDiffAt

end
end KPZ.CurrentDerivatives
