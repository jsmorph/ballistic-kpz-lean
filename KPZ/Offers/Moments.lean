module

public import KPZ.Offers.Orthogonal

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

variable {ι : Type*} {G : Finset ι} {P : ι → Probe n}

private theorem row (ht : Overlap G P D) (hs : ∀ i ∈ G, (P i).region ⊆ B)
    (t : ℝ≥0) (m : ℕ) {i : ι} (hi : i ∈ G) :
    (∫ r, Probe.signal B t (P i) r * (total B t G P r)^(2*m+1) ∂Ramp.law B t n) ≤
      ((2*m:ℝ)+1)*D*2^(2*m)*((∫ r, (total B t G P r)^(2*m) ∂Ramp.law B t n)+D^(2*m)) := by
  classical
  obtain ⟨T,hT,hc,hd⟩ := ht i hi
  have h₀ : ∀ j ∈ G \ T, (P j).region ⊆ B := fun _ hj => hs _ (Finset.mem_sdiff.mp hj).1
  have h₁ : ∀ j ∈ G \ T, (P i).Apart (P j) := fun _ hj =>
    hd _ (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
  have he := far_orthogonal (hs _ hi) h₀ h₁ t (2*m+1)
  have hp := mixed_int B t (P i) G P (2*m+1)
  have hq := mixed_int B t (P i) (G\T) P (2*m+1)
  apply le_trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right he))
  rw [←integral_sub hp hq]
  let c := ((2*m:ℝ)+1)*D*2^(2*m)
  have hf := (power_int B t G P (2*m)).add (integrable_const (D^(2*m)))
  have hh : (∫ r, c*((total B t G P r)^(2*m)+D^(2*m)) ∂Ramp.law B t n) =
      c*((∫ r, (total B t G P r)^(2*m) ∂Ramp.law B t n)+D^(2*m)) := by
    rw [integral_const_mul,integral_add (power_int _ _ _ _ _) (integrable_const _),
      integral_const,probReal_univ,one_smul]
  apply le_trans _ hh.le
  apply integral_mono (hp.sub hq) (hf.const_mul c)
  intro r
  have hsub : |total B t G P r - total B t (G\T) P r| ≤ D := by
    have h := Finset.sum_sdiff (f := fun j => Probe.signal B t (P j) r) hT
    change total B t (G\T) P r + total B t T P r = total B t G P r at h
    rw [←h,add_sub_cancel_left]
    exact (total_bound _ _ _ _ _).trans hc
  simp only [Pi.sub_apply,Pi.add_apply,←mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (centered_bound _ _ _ _ _)).trans (difference hsub m)

/-- Arbitrarily high even moments of sums of bounded probes, with only the local
overlap condition. -/
theorem signal_moment (hD : 1 ≤ D) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) (B : Box) (t : ℝ≥0) (n : ℕ) (G : Finset ι) (P : ι → Probe n),
      Overlap G P D → (∀ i ∈ G, (P i).region ⊆ B) → ∀ Q : ℝ, 1 ≤ Q → (G.card:ℝ) ≤ Q^2 →
      (∫ r, (total B t G P r)^(2*m) ∂Ramp.law B t n) ≤ C*Q^(2*m) := by
  induction m with
  | zero => exact ⟨1,zero_lt_one,by intros; simp⟩
  | succ m ih =>
    obtain ⟨C,hC,hh⟩ := ih
    let c := ((2*m:ℝ)+1)*D*2^(2*m)
    have hc : 0 < c := by unfold c;positivity
    refine ⟨c*(C+D^(2*m)),by positivity,?_⟩
    intro ι B t n G P ho hs Q hQ hG
    have he : ∀ r, (total B t G P r)^(2*m.succ) =
        ∑ i ∈ G, (Probe.signal B t (P i) r * (total B t G P r)^(2*m+1)) := by
      intro r
      rw [←Finset.sum_mul]
      change (total B t G P r)^(2*m.succ) = total B t G P r * _
      rw [show 2*m.succ=2*m+1+1 by omega,pow_succ']
    simp_rw [he]
    rw [integral_finsetSum _ (fun _ _ => mixed_int _ _ _ _ _ _)]
    have hm := hh ι B t n G P ho hs Q hQ hG
    have hm' : (∫ r, (total B t G P r)^(2*m) ∂Ramp.law B t n)+D^(2*m) ≤
        (C+D^(2*m))*Q^(2*m) := by
      rw [add_mul]
      exact add_le_add hm (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hQ))
    apply (Finset.sum_le_sum (s := G) fun _ hi =>
      (row ho hs t m hi).trans (mul_le_mul_of_nonneg_left hm' hc.le)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hG (by positivity)).trans_eq
    rw [Nat.mul_succ,pow_add]
    unfold c;ring

end
end KPZ.Offers
