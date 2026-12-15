module

public import KPZ.HeightMoments.Approximation
public import KPZ.Barrier.Continuous.Minimum

@[expose] public section

namespace KPZ.EndpointMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Calibration Fields Real
noncomputable section

variable {α a : ℝ} {t : ℝ≥0} {x : ℤ} {n : ℕ}

open Intervals HeightMoments Barrier

variable {ξ : Timeline}

/-- Least maximal signed cost over path portions from the origin to x,
clipped at the free speed times the duration. -/
def Z0 (n : ℕ) (x : ℤ) := RealTime.clipped n {0} {x}

@[fun_prop] theorem measurable_Z0 (n : ℕ) (x : ℤ) : Measurable (Z0 n x) :=
  RealTime.measurable_clipped _ _ _

theorem Z0_nonneg (n : ℕ) (x : ℤ) (ξ : Timeline) : 0 ≤ Z0 n x ξ :=
  RealTime.clipped_nonneg _ _ _ _

theorem Z0_upper (n : ℕ) (x : ℤ) (ξ : Timeline) : Z0 n x ξ ≤ speed*n := by
  simpa only [Z0,NNReal.coe_natCast] using RealTime.clipped_le n {0} {x} ξ

theorem minimum_maximal_cost (n : ℕ) :
    ∀ᵐ ξ ∂process, ∀ x : ℤ,
      IsLeast (insert (speed*n) (RealTime.costs n {0} {x} ξ)) (Z0 n x ξ) := by
  filter_upwards [RealTime.minimum_maximal_cost n] with ξ h x
  simpa only [Z0,NNReal.coe_natCast] using h {0} {x} (Set.finite_singleton _)

theorem Q0_le_Z0 (h : Ordered n ξ) (x : ℤ) : Q0 n 0 x (ξ (0,n)) ≤ Z0 n x ξ := by
  apply le_csInf
  · exact ⟨_,mul_nonneg speed_pos.le (NNReal.coe_nonneg _),Or.inl le_rfl⟩
  rintro _ ⟨_,hr|⟨D,p,hp,hu⟩⟩
  · rw [Q0]
    exact (sub_le_self _ (score0_nonneg _ _ _)).trans hr
  obtain ⟨i,hi,j,hj,_,hp⟩ := hp
  rw [Set.mem_singleton_iff] at hi hj
  subst i j
  obtain ⟨w,hw,he,hs⟩ := hp.path
  have hl := PressureBlocks.score0_of_leg (D := D) (k := p.sum) (y := x) h.finite
    ⟨w,hw,he,hs.ge⟩
  have h₁ := hu 0 (cut_zero _) _ (cut_end _) (NNReal.coe_nonneg _)
  rw [ledger,earned_end hp,ledger,h.zero] at h₁
  simp only [empty,List.length_nil,earned,List.take_zero,List.sum_nil,Nat.cast_zero,
    sub_zero] at h₁
  rw [Q0]
  exact (sub_le_sub_left hl _).trans h₁

theorem Z0_le_integer (h : Ordered n ξ) (x : ℤ) :
    Z0 n x ξ ≤ cost {0} {x} (units n ξ) + 2*speed := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let r := cost {0} {x} (units n ξ) + ε
  rcases le_total (speed*n) r with hr|hr
  · unfold r at hr
    linarith only [Z0_upper n x ξ,hr,speed_pos]
  obtain ⟨D,P,hp,h₀,h₁,hl⟩ := passage_of_cost_lt
    (show cost {0} {x} (units n ξ) < r from lt_add_of_pos_right _ hε) hr
  rw [Set.mem_singleton_iff] at h₀ h₁
  obtain ⟨p,hq,hf⟩ := h.lift (n := n) (by simp) hp n le_rfl
  rw [h₀,h₁] at hq
  have hx : x ∈ D := h₁ ▸ hp.1 n le_rfl
  have hu : Under n (ledger ξ D p) (r + 2*speed) := h.round (D := D) (p := p) (P := P)
    (by simpa using hf) (by simpa using hl)
  rw [← NNReal.coe_natCast] at hq
  refine (RealTime.PassageAt.bound (t := n) (S := {0}) (U := {x})
    ⟨D,p,⟨_,rfl,_,rfl,hx,hq⟩,hu⟩).trans_eq (by unfold r; ring)

end

end KPZ.EndpointMoments
