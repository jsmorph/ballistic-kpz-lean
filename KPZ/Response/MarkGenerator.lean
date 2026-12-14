module

public import KPZ.Response.MarkDepth
public import KPZ.Response.MarkTransfer
public import KPZ.Vertical

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Marks

open scoped ENNReal
open Intervals

structure Controlled (G : Slices → ℝ) (c : ℕ) : Prop where
  measurable : Measurable G
  positive : 1 ≤ c
  localize : ∀ L ω, Tame L ω → Local ω (window 0 (8*(c+L))) G
  bound : ∀ L p, Tame L p.1 → Tame L p.2 → |G p| ≤ 8*((c:ℝ)+L)

variable {G : Slices → ℝ} {c L : ℕ} {ω : Slice}

theorem Controlled.jump_measurable (h : Controlled G c) (x : ℤ) : Measurable (jump G x) :=
  (h.measurable.comp (measurable_after x)).sub (h.measurable.comp (measurable_before x))

theorem Controlled.jump_norm (h : Controlled G c) (hω : Tame L ω) :
    ∑' x : ℤ, marksSum x (fun p => ‖jump G x p‖ₑ) ω ≤
      ENNReal.ofReal (2448*((c:ℝ)+L)^3) := by
  let D := 8*(c+L)
  let R := (c:ℝ)+L
  have hR : 1 ≤ R := by unfold R; exact_mod_cast (show 1 ≤ c + L by have := h.positive; omega)
  have hR' : 0 ≤ R := zero_le_one.trans hR
  have hlocal := h.localize L ω hω
  rw [tsum_eq_sum (s := window 0 D)]
  rotate_left
  · intro x hx
    apply Finset.sum_eq_zero
    intro k hk
    simp [jump_zero hω.consistent hlocal (Finset.mem_range.mp hk) hx]
  simp only [marksSum,Real.eNorm_eq_ofReal_abs]
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ x ∈ window 0 D, 9*R*(16*R) := by
      apply Finset.sum_le_sum
      intro x hx
      have hcount : (count x ω : ℝ) ≤ 9*R := by
        have hcx := hω.count_le x
        have hxd : x.natAbs ≤ D := by simpa using hx
        have hle : count x ω ≤ 9*(c+L) := by unfold D at hxd; omega
        unfold R
        exact_mod_cast hle
      calc
        _ ≤ ∑ _k ∈ Finset.range (count x ω), 16*R := by
          apply Finset.sum_le_sum
          intro k hk
          have h₁ := hω.split (split_after hω.consistent (Finset.mem_range.mp hk))
          have h₂ := hω.split (split_before hω.consistent (Finset.mem_range.mp hk))
          apply (abs_sub _ _).trans
          exact (add_le_add (h.bound L _ h₁.1 h₁.2) (h.bound L _ h₂.1 h₂.2)).trans
            (by unfold R; linarith)
        _ ≤ _ := by
          rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcount (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,window_card]
      have hsize : ((2*D+1:ℕ):ℝ) ≤ 17*R := by
        unfold D
        push_cast
        unfold R at *
        linarith only [hR]
      apply (mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ 9*R*(16*R))).trans
      change _ ≤ 2448 * R^3
      exact le_of_eq (by ring)

def totalJump (G : Slices → ℝ) (p : Slices) := ∑' x : ℤ, jump G x p

theorem Controlled.generator (h : Controlled G c) (t : ℝ≥0) :
    Integrable (totalJump G) (law 0 t) ∧
      (∫ p, totalJump G p ∂law 0 t) = ∫ ω, G (ω,empty) - G (empty,ω) ∂clocks t := by
  have hi : ∫⁻ ω, ∑' x, marksSum x (fun p => ‖jump G x p‖ₑ) ω ∂clocks t < ∞ := by
    have he := ((level_moment t c 3).const_mul 2448).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at he
    apply lt_of_le_of_lt _ he
    apply lintegral_mono_ae
    filter_upwards [tame t] with ω hω
    rw [Real.norm_of_nonneg (by positivity)]
    exact h.jump_norm hω
  obtain ⟨hf,he⟩ := transfer h.jump_measurable hi
  refine ⟨hf,he.trans (integral_congr_ae ?_)⟩
  filter_upwards [tame t] with ω hω
  have hlocal := h.localize _ _ hω
  rw [tsum_eq_sum (s := window 0 (8*(c+level ω)))]
  · exact telescope_slice hω.consistent hlocal
  · intro x hx
    exact Finset.sum_eq_zero fun _ hk =>
      jump_zero hω.consistent hlocal (Finset.mem_range.mp hk) hx

end Marks

end Response

end
end KPZ
