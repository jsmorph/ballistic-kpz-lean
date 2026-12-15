module

public import KPZ.ReferenceCompact.Model

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}
open KPZDirectedLandscape
open scoped Intrinsic
open Intrinsic (Passage)
open KPZDirectedLandscape.FieldProbability
variable {Q : FieldLaw} {L : Set R4up} {δ ε : ℝ} {κ : ℕ → ℕ} {F : Passage}

theorem corner_within {x : R4up} {M : ℝ} (hc : atCorner n x v₀)
    (hM : 4+2*M ≤ K) (hK : 1 ≤ K) (hbig : 10*K^2 ≤ n)
    (hδ : 1 ≤ K*δ) (hn : 4 ≤ δ*n^3)
    (hx : ‖x.val‖ ≤ M) (hg : 2*δ ≤ x.val.2.2.2 - x.val.2.1) :
    Within K n v₀ := by
  have he : 1 ≤ (n:ℝ) := by linarith only [hbig,one_le_pow₀ hK (n := 2)]
  have hp := zero_lt_one.trans_le he
  have hk := zero_lt_one.trans_le hK
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hx
  obtain ⟨ha,hs,hb,ht⟩ := hc
  have h₂ : 1+(n:ℝ)^2*M ≤ K*n^2/2 := by
    linarith only [one_le_pow₀ he (n := 2),mul_le_mul_of_nonneg_right hM (sq_nonneg (n:ℝ))]
  have h₃ : 1+(n:ℝ)^3/2*M ≤ K*n^3/4 := by
    linarith only [one_le_pow₀ he (n := 3),mul_le_mul_of_nonneg_right hM
      (show 0 ≤ (n:ℝ)^3 by positivity)]
  refine ⟨hK,hbig,(Intrinsic.corner_size (by positivity) ha hx.1).trans h₂,
    (Intrinsic.corner_size (by positivity) hb hx.2.2.1).trans h₂,
    (Intrinsic.corner_size (by positivity) hs hx.2.1).trans h₃,
    (Intrinsic.corner_size (by positivity) ht hx.2.2.2).trans h₃,?_⟩
  have h₁ : |(v₀.2.1:ℝ)-(n:ℝ)^3/2*x.val.2.1| ≤ 1 := hs.close
  have h₂ : |(v₀.2.2.2:ℝ)-(n:ℝ)^3/2*x.val.2.2.2| ≤ 1 := ht.close
  have hl : δ*n^3/2 ≤ (v₀.2.2.2:ℝ)-v₀.2.1 := by
    linarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ (n:ℝ)^3 by positivity),
      hn,(abs_le.mp h₁).2,(abs_le.mp h₂).1]
  linarith only [mul_le_mul_of_nonneg_left hl hk.le,
    mul_le_mul_of_nonneg_right hδ (show 0 ≤ (n:ℝ)^3 by positivity)]

theorem corners (hL : IsCompact L) (hne : L.Nonempty) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop, 0 < n ∧
      ∀ x ∈ L, ∀ v, atCorner n x v → Within K n v := by
  obtain ⟨M,δ,hM,hδ,_,hm⟩ := Intrinsic.compact_window hL hne
  let K := max (4+2*M) (1/δ)
  have hk : 4+2*M ≤ K := le_max_left _ _
  have hK : 1 ≤ K := by linarith
  have hd : 1 ≤ K*δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  refine ⟨K,hK,?_⟩
  have ht := ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hδ
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (10*K^2),
    ht.eventually_ge_atTop 4] with n hn hb hg
  exact ⟨hn,fun x hx v hc => corner_within hc hk hK hb hd hg (hm _ hx).1 (hm _ hx).2⟩

end
end KPZ.ReferenceCompact
