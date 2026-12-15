module

public import KPZ.Response.AnnulusFree

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open Band

variable {S : Set ℝ} {y : Input} {J : Prizes} {a b L D p Y : ℝ} {N : ℝ≥0}
    {i j k x : ℤ} {w : List Move}

theorem Sampled.free_problem (h : Sampled S y) (h₀ : 0 ∈ S) (hN : (N:ℝ) ∈ S) (hn : 0 < N)
    (hw : (objective J N).Near y L i w) (hl : L ≤ beta N) :
    Comparison.Motion.Problem S N 1 0 N (J.site i-J.site i)
      (endpoint (J.site i) w-J.site i) (around (J.site i) y) := by
  have ht := NNReal.coe_pos.mpr hn
  have h₁ := h.cost h₀ hN ht.le hw.1.2.1 rfl
  have hs : Slab S N 0 N := ⟨h₀,hN,neg_nonpos.mpr ht.le,ht,le_rfl⟩
  have hi : Near N 1 (J.site i-J.site i) := by simp [Near,(spatialWidth_pos hn).le]
  apply Comparison.Motion.Problem.free hs (by simp) hi (reaches_around _ h₁.1)
  rw [passage_around,passage_around]
  have h₂ := score0_le_seed (h.depth _ h₀ _ hN (J.site i)) (J.site i)
  have h₃ := h₁.2
  simp only [Q0,span ht.le,sub_zero,earned,objective] at h₃ ⊢
  linarith only [h₂,h₃,near_free hw,hl,beta_pos N]

theorem Sampled.free_portion (h : Sampled S y) (h₀ : 0 ∈ S) (hN : (N:ℝ) ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (hs : 0 ≤ a) (hab : a < b) (ht : b ≤ N)
    (hw : (objective J N).Near y L i w) (hj : Stop y a (J.site i) w j)
    (hk : Stop y b (J.site i) w k) :
    Portion S 0 N a b (J.site i-J.site i) (endpoint (J.site i) w-J.site i)
      (j-J.site i) (k-J.site i) L (around (J.site i) y) := by
  obtain ⟨u,f,v,rfl,he,rfl,rfl⟩ := h.portion h₀ ha hb hN hs hab.le ht hw.1 hj hk
  have h₁ := h.cost h₀ ha hs he.front rfl
  have h₂ := h.cost ha hb hab.le he.middle rfl
  have h₃ := h.cost hb hN ht he.back rfl
  rw [endpoint_append,endpoint_append]
  refine ⟨ha,hb,hab,h.route _ h₀ ha hs he.front rfl,reaches_around _ h₂.1,
    h.route _ hb hN ht he.back rfl,?_⟩
  rw [passage_around,passage_around,passage_around,passage_around]
  have h₄ := score0_le_seed (h.depth _ h₀ _ hN (J.site i))
    (endpoint (endpoint (endpoint (J.site i) u) f) v)
  have h₅ := near_free hw
  rw [score_append,score_append] at h₅
  simp only [Q0,objective,span hs,span hab.le,span ht,span N.coe_nonneg,earned,Nat.cast_add]
    at h₁ h₂ h₃ h₅ ⊢
  linarith only [h₁.2,h₂.2,h₃.2,h₄,h₅]

theorem Sampled.move (h : Sampled S y) (h₀ : 0 ∈ S) (hN : (N:ℝ) ∈ S)
    (hD : 1 ≤ D) (hp : 1 ≤ p) (hY : 1 ≤ Y)
    (hm : Moving 1 D p S N Y (around (J.site i) y))
    (ha : a ∈ S) (hb : b ∈ S) (hs : 0 ≤ a) (hab : 1 ≤ b-a) (ht : b ≤ N)
    (hw : (objective J N).Near y L i w) (hl : L ≤ beta (duration a b))
    (hj : Stop y a (J.site i) w j) (hk : Stop y b (J.site i) w k) :
    |(k:ℝ)-j| ≤ D*(Y+log (2+N))^p*spatialWidth (duration a b) := by
  have hab' : a < b := by linarith
  have hn : 0 < N := NNReal.coe_pos.mp (by linarith)
  have h₁ : 1 ≤ duration a b := by
    rw [← NNReal.coe_le_coe,NNReal.coe_one,span hab'.le]
    exact hab
  have h₂ : duration a b ≤ N := by
    rw [← NNReal.coe_le_coe,span hab'.le]
    linarith
  have h₃ := h.free_problem h₀ hN hn hw (hl.trans (beta_mono (span_pos hab') h₂))
  have h₄ := h.free_portion h₀ hN ha hb hs hab' ht hw hj hk
  have he : spanScale a b = duration a b := max_eq_right h₁
  have h₅ := (hm h₃ h₄ (Allowance.of_le (h₁.trans h₂) hY h₃ h₄ (by rwa [he]))).1
  simp only [he,Int.cast_sub,sub_sub_sub_cancel_right] at h₅
  have h₆ := bracket_mono (by norm_num) h₁ N Y
  simp only [bracket,NNReal.coe_one,div_one] at h₆
  have h₇ := zero_le_one.trans (hY.trans (bracket_ge N (duration a b) Y))
  exact h₅.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow h₇ h₆ (zero_le_one.trans hp))
      (zero_le_one.trans hD)) (spatialWidth_pos (span_pos hab')).le)

def Global (S : Set ℝ) (N : ℝ≥0) (R : ℕ) (A : ℝ) (y : Input) :=
  ∀ ⦃J : Prizes⦄ ⦃i : ℤ⦄ ⦃w : List Move⦄ ⦃L : ℝ⦄,
    J.site i ∈ window 0 R → (objective J N).Near y L i w →
    ∀ ⦃a b : ℝ⦄, a ∈ S → b ∈ S → 0 ≤ a → 1 ≤ b-a → b ≤ N → L ≤ beta (duration a b) →
      ∀ ⦃j k : ℤ⦄, Stop y a (J.site i) w j → Stop y b (J.site i) w k →
        |(k:ℝ)-j| ≤ A * spatialWidth (duration a b)

theorem global_motion :
    ∃ D p : ℝ, 1 ≤ D ∧ 1 ≤ p ∧ ∀ (S : Set ℝ), S.Countable → 0 ∈ S →
      ∀ N : ℝ≥0, 1 ≤ N → (N:ℝ) ∈ S → ∀ Y : ℝ, 1 ≤ Y → ∀ R : ℕ,
        Except law ((2*R+1:ℝ)*(D*exp (-Y)))
          (Global (Band.cuts S) N R (D*(Y+log (2+N))^p)) := by
  obtain ⟨D,p,hD,hp,hh⟩ := motion Range.estimates (le_refl (1:ℝ))
  refine ⟨D,p,hD,hp,?_⟩
  intro S hS h₀ N hn hN Y hY R
  let E := fun x => {y | ¬Moving 1 D p (Band.cuts S) N Y (around x y)}
  have he (x : ℤ) : law.real (E x) ≤ D*exp (-Y) :=
    (hh _ (cuts_countable hS) _ hn _ hY).pull (around_law x)
  have hg : Except law ((2*R+1:ℝ)*(D*exp (-Y)))
      (fun y => y ∉ ⋃ x ∈ window 0 R, E x) := by
    unfold Comparison.Endpoint.Except
    simp only [not_not,Set.ofPred_mem_eq]
    apply (measureReal_biUnion_finset_le _ _).trans
    apply (Finset.sum_le_sum (fun x _ => he x)).trans
    simp [window_card]
  apply hg.eventually
  filter_upwards [sampled hS] with y hy hv J i w L hi hw a b ha hb hs hab ht hL j k hj hk
  have hm : Moving 1 D p (Band.cuts S) N Y (around (J.site i) y) :=
    Classical.byContradiction (p := Moving 1 D p (Band.cuts S) N Y (around (J.site i) y))
      fun h => hv (Set.mem_iUnion₂.mpr ⟨_,hi,h⟩)
  exact hy.move (subset_cuts _ h₀) (subset_cuts _ hN) hD hp hY hm ha hb hs hab ht hw hL hj hk

end Annulus

end Coordinates

end Response

end
end KPZ
