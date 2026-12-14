module

public import KPZ.Response.WalkCosts

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration Equilibrium

variable {n R : ℕ} {c u : ℝ} {ω : Slice} {x : Heights}

theorem PathCosts.lower (h : PathCosts n c u (reverse ω)) (hω : Regular ω) (x : Heights) :
    -(u*beta n) ≤ gain walk n 0 (x,ω) := by
  simp only [gain,output,walk_zero,sub_zero]
  rcases h.1.2 with h₁|⟨k,hk,h₁⟩
  · have h₂ := evolution_ge (fun i => walk i x) hω 0
    rw [walk_zero] at h₂
    linarith
  obtain ⟨B,w,hw,he,hs⟩ := score_has_path hk
  have h₂ := path_le_evolution (fun i => walk i x) hω hw
  rw [he,walk_zero,zero_add,hs] at h₂
  linarith

theorem PathCosts.constrained (h : PathCosts n c u (reverse ω)) (hx : WalkCosts n c u x)
    {B : Box} {w : List Move} (hp : Path (reverse ω B) 0 w)
    (he : evolution (fun i => walk i x) ω 0 = walk (endpoint 0 w) x + score w)
    {y : ℤ} (hy : visits 0 w y) :
    gain walk n 0 (x,ω) + costSlope n (c/4)* |(y:ℝ)| ≤ 2*u*beta n := by
  have h₁ := h.2 _ _ _ hp hy
  have h₂ := h.2 _ _ _ hp (visits.finish _ _)
  have h₃ := (le_abs_self _).trans (hx (endpoint 0 w))
  simp only [gain,output,walk_zero,sub_zero,he]
  unfold costSlope at h₁ h₂ h₃ ⊢
  linarith

theorem PathCosts.gain (h : PathCosts n c u (reverse ω)) (hω : Regular ω)
    (hx : WalkCosts n c u x) (hu : 0 ≤ u) :
    |Response.gain walk n 0 (x,ω)| ≤ 2*u*beta n := by
  obtain ⟨B,w,hp,he⟩ := evolution_attained (fun i => walk i x) hω 0
  rw [abs_le]
  refine ⟨by linarith [h.lower hω x,mul_nonneg hu (beta_pos n).le],?_⟩
  simpa using h.constrained hx hp he (visits.start _ _)

theorem PathCosts.local_eq (h : PathCosts n c u (reverse ω)) (hω : Regular ω)
    (hx : WalkCosts n c u x) (hn : 0 < n) (hc : 0 < c) (hc' : c ≤ 1)
    (hu : 0 < u) (hr : 12/c * u * spatialWidth n ≤ R) :
    localGain n R (-floorSize n R) 0 (x,ω) = Response.gain walk n 0 (x,ω) := by
  obtain ⟨B,hB,h₁⟩ := ((eventually_ge_atTop (window 0 R)).and (evolution_stabilizes hω 0)).exists
  obtain ⟨w,hp,he⟩ := height_attained 1 (fun i => walk i x) (reverse ω B) 0
  simp only [reverse,List.reverse_reverse,nsmul_one] at he
  rw [h₁] at he
  have hw := width_pos_nat hn
  have ha := beta_pos (n:ℝ≥0)
  have hl := h.lower hω x
  have hi : inside (window 0 R) 0 w := by
    apply inside.of_visits
    intro y hy
    have hs := h.constrained hx hp he hy
    rw [mem_window,sub_zero,← Nat.cast_le (α := ℝ),cast_abs_int]
    apply le_trans _ hr
    have h₂ : costSlope n (c/4) * |(y:ℝ)| ≤ 3*u*beta n := by linarith
    apply le_of_mul_le_mul_left _ (costSlope_pos (by exact_mod_cast hn : 0 < (n:ℝ≥0)) (by positivity : 0 < c/4))
    exact h₂.trans_eq (by unfold costSlope; field_simp; norm_num)
  rw [localGain_zero,restricted_of_inside _ _ _ hω hB hp hi he,max_eq_right]
  apply le_trans _ hl
  rw [neg_le_neg_iff,floorSize,mul_comm u]
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [le_div_iff₀ hw]
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hu.le
    ((one_le_div hc).mpr (by linarith))) hw.le).trans hr

theorem PathCosts.local_error (h : PathCosts n c u (reverse ω)) (hω : Regular ω)
    (hx : WalkCosts n c u x) (hn : 0 < n) (hc : 0 < c) (hc' : c ≤ 1) (hu : 0 < u)
    {M : ℝ} (hM : 0 ≤ M) (hr : spatialWidth n ≤ R) :
    |Response.gain walk n 0 (x,ω) - localGain n R (-floorSize n R) 0 (x,ω)| ≤
      u^(M+1) * ((2+12/c)*(12/c)^M * beta n * (spatialWidth n / R)^M) := by
  have hw := width_pos_nat hn
  have ha := beta_pos (n:ℝ≥0)
  have hr₀ := hw.trans_le hr
  rcases le_or_gt (12/c*u*spatialWidth n) (R:ℝ) with hs|hs
  · rw [h.local_eq hω hx hn hc hc' hu hs,sub_self,abs_zero]
    positivity
  have hf : floorSize n R ≤ 12/c * u * beta n := by
    rw [floorSize,mul_comm]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).mpr hs.le) ha.le
  have h₁ : localGain n R (-floorSize n R) 0 (x,ω) ≤ 2*u*beta n := by
    rw [localGain_zero]
    apply (restricted_le _ _ _ _ hω).trans
    exact max_le (le_trans (neg_nonpos.mpr (floorSize_pos hn hr).le) (by positivity))
      (le_trans (le_abs_self _) (h.gain hω hx hu.le))
  have h₂ : -floorSize n R ≤ localGain n R (-floorSize n R) 0 (x,ω) := by
    rw [localGain_zero]
    exact le_max_left _ _
  have hh : |Response.gain walk n 0 (x,ω) - localGain n R (-floorSize n R) 0 (x,ω)| ≤
      (2+12/c)*u*beta n := by
    have hh' : 1 ≤ 12/c := (one_le_div hc).mpr (by linarith)
    have he := mul_le_mul_of_nonneg_right hh' (mul_pos hu ha).le
    rw [abs_sub_le_iff]
    constructor
    · linarith [(abs_le.mp (h.gain hω hx hu.le)).2]
    · linarith [h.lower hω x]
  have he : 1 ≤ 12/c*u*(spatialWidth n/R) := by
    rw [← mul_div_assoc,one_le_div hr₀]
    exact hs.le
  apply hh.trans
  apply (le_mul_of_one_le_right (by positivity) (one_le_rpow he hM)).trans_eq
  rw [mul_rpow (by positivity : 0 ≤ 12/c*u) (by positivity),
    mul_rpow (by positivity : 0 ≤ 12/c) hu.le,rpow_add hu,rpow_one]
  ring

end Response

end
end KPZ
