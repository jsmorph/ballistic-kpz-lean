module

public import KPZ.PressureBlocks.Dyad
public import KPZ.PressureBlocks.WeightCompare

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real
open scoped Witness

namespace Dyad

variable {α θ H : ℝ} {T : ℕ}

def CrossTail (α : ℝ) (i T : ℕ) (H L : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ T*duration i → ∀ S U : Set ℤ,
    Short S (radius α i) ∨ Short U (radius α i) →
    ∀ u : ℝ, (grid 1 n).real (link (block 0 n S) (block 0 n U) (-(u*amplitude α i))) ≤
      L*exp (-H*u)

namespace Setup

variable (A : Setup α)

theorem cross_tail (A : Setup α) (hT : 0 < T) (hH : 0 < H) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ i : ℕ in atTop, CrossTail α i T H L := by
  obtain ⟨C,hC,hc⟩ := A.small_scale H
  let δ := 1/(16*(T:ℝ))
  let d := A.ρ/16
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : 0 < d := div_pos A.rho (by norm_num)
  let N := count d
  let B : ℝ := (T+1:ℝ)*C
  have hB : 0 < B := by unfold B; positivity
  let L := 4*(count δ*N*(count δ):ℕ)*(3*exp (B+H*(4*A.D)))
  have hL : 0 < L := by unfold L N count; positivity
  have hi := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by norm_num)
  refine ⟨L,hL,?_⟩
  filter_upwards [A.cost (show (0:ℝ)<1/16 by norm_num),hi.eventually_ge_atTop 16,hc]
    with i ha hi hm n hn S U hSU u
  obtain ⟨m,hm,hm',hβ⟩ := hm
  let a := amplitude α i
  let W := radius α i
  let h := duration i/8
  let k := (T+1)*duration i
  have ha₀ : 0 < a := amplitude_pos _ _
  have hW : 0 < W := radius_pos _ _
  have hh : (2:ℝ)^i/16 ≤ h := by
    have h₁ : duration i ≤ 16*h := by unfold h duration; omega
    rw [← cast_duration,div_le_iff₀' (by norm_num)]
    exact_mod_cast h₁
  have h₁ : δ*((T:ℝ)*2^i) ≤ h := by
    rw [show δ*((T:ℝ)*2^i) = (2:ℝ)^i/16 by unfold δ; field_simp]
    exact hh
  have h₂ : (n:ℝ) ≤ T*(2:ℝ)^i := by rw [← cast_duration]; exact_mod_cast hn
  have h₃ : n+3*h ≤ k := by
    unfold k h
    rw [Nat.succ_mul T]
    omega
  have h₄ (l : ℕ) (hl : h ≤ l) (hl' : l ≤ 2*h) (x y : ℤ) (hxy : |(y:ℝ)-x| ≤ d*W) :
      1/2 ≤ (clocks l).real (offer l x y (2*A.D*a)) := by
    have ht := hh.trans (Nat.cast_le.mpr hl)
    apply ha l (by linarith) (by unfold h at hl'; omega)
    apply hxy.trans
    rw [show d*W = A.ρ*((2:ℝ)^i/16)*angle α i by unfold d W radius; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht A.rho.le) (angle_pos _ _).le
  let v := (u-4*A.D)*a
  let p := 3*exp (B+H*(4*A.D)-H*u)
  have hp : 0 < p := by unfold p; positivity
  have he : 4*(count δ*N*(count δ):ℕ)*p = L*exp (-H*u) := by
    unfold p L
    rw [mul_assoc _ (3*_),mul_assoc 3,← exp_add]
    congr 3
    ring
  rw [← he]
  rcases le_or_gt u (4*A.D) with hu|hu
  · apply le_trans (b := 1)
    · exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans probReal_univ.le
    have hp' : 1 ≤ p := by
      have h₅ := one_le_exp (show 0 ≤ B+H*(4*A.D)-H*u
        by linarith [mul_le_mul_of_nonneg_left hu hH.le])
      unfold p
      linarith
    have hN : 1 ≤ (count δ*N*count δ:ℕ) := by unfold N count; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hN' : (1:ℝ) ≤ (count δ*N*count δ:ℕ) := by exact_mod_cast hN
    exact one_le_mul_of_one_le_of_one_le (by linarith) hp'
  have hu' := sub_pos.mpr hu
  have hv : 0 ≤ v := (mul_pos hu' ha₀).le
  have hr : 2*A.D*a+(-(u*a)+2*A.D*a) ≤ -v := by unfold v; linarith
  have hb : 3*exp (B-v/beta m) ≤ p := by
    have h : H*(u-4*A.D) ≤ v/beta m := by
      rw [le_div_iff₀ (beta_pos _),mul_comm H,mul_assoc]
      exact mul_le_mul_of_nonneg_left hβ hu'.le
    unfold p
    exact mul_le_mul_of_nonneg_left (exp_monotone (by linarith)) (by norm_num)
  have hm₀ : (0:ℝ≥0) < m := by exact_mod_cast hm
  have hk (l : ℕ) (hl : l ≤ k) : ((l:ℝ≥0):ℝ) ≤ B*((m:ℝ≥0):ℝ) := by
    push_cast
    apply (Nat.cast_le.mpr hl).trans
    unfold k B
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,cast_duration,mul_assoc]
    exact mul_le_mul_of_nonneg_left hm' (by positivity)
  rcases hSU with hS|hU
  · obtain ⟨X,hX⟩ := hS.anchors hW hd
    apply le_trans (free_block hδ (by positivity) h₁ h₂ h₃ X
      (freeAnchors U (mul_pos hd hW).le) h₄ hv hr hp.le ?_)
    · simp only [N,mul_one,le_refl]
    intro j j' l hl hl'
    obtain ⟨x,hx⟩ := hX j
    rw [hx]
    apply (offers_start hm₀ (by exact_mod_cast hl) (hk _ hl') x _).trans
    apply le_trans _ hb
    linarith [exp_pos (B-v/beta m)]
  · obtain ⟨Y,hY⟩ := hU.anchors hW hd
    apply le_trans (free_block hδ (by positivity) h₁ h₂ h₃
      (freeAnchors S (mul_pos hd hW).le) Y h₄ hv hr hp.le ?_)
    · rw [mul_one,mul_comm (count δ)]
    intro j j' l hl hl'
    obtain ⟨y,hy⟩ := hY j'
    rw [hy]
    exact (offers_finish hm₀ (by exact_mod_cast hl) (hk _ hl') _ y).trans hb


theorem free_bound (A : Setup α) (hT : 0 < T) (hθ : 0 < θ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, n ≤ T*duration i →
      ∀ D : Box, ∀ S U : Set ℤ, Short S (radius α i) ∨ Short U (radius α i) →
      meanFree D n (θ/amplitude α i) S U ≤ factor M := by
  obtain ⟨L,hL,h⟩ := A.cross_tail hT (by positivity : 0 < 8*θ)
  refine ⟨exp (1/2)+L,by linarith [add_one_le_exp (1/2)],?_⟩
  filter_upwards [h] with i h n hn D S U hSU
  apply free_bound_of_savings hθ (amplitude_pos _ _) hL
  exact fun u _ => (crossing_prob (h := 0) (Nat.zero_add n).le _ _ _ _).trans
    (h n hn S U hSU u)

theorem high_savings (A : Setup α) (hT : 0 < T) {p : ℝ} (hp : 0 < p) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, n ≤ T*duration i →
      ∀ S U : Set ℤ, Short S (radius α i) ∨ Short U (radius α i) →
      (grid 1 n).real (link (block 0 n S) (block 0 n U) (-(R*amplitude α i))) ≤ p := by
  obtain ⟨L,_,h⟩ := A.cross_tail hT zero_lt_one
  have he := tendsto_exp_neg_atTop_nhds_zero.const_mul L
  rw [mul_zero] at he
  obtain ⟨R,hR,hr⟩ := ((eventually_gt_atTop 0).and (he.eventually (gt_mem_nhds hp))).exists
  refine ⟨R,hR,?_⟩
  filter_upwards [h] with i h n hn S U hSU
  apply (h _ hn _ _ hSU R).trans
  rw [neg_one_mul]
  exact hr.le

end Setup
end Dyad

end
end KPZ.PressureBlocks
