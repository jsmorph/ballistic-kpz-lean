module

public import KPZ.Fields.FanBudget

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

def FanTail : Prop :=
  ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
    ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ → ∀ m : ℕ, (m : ℝ) ≤ 10 * spatialWidth t →
      BothWays t (fun _ : Fin m => 0) Fan.site (C * beta t * u^p) (C * exp (-u))

namespace Fan

variable {t : ℝ≥0} {m n k : ℕ} {u p C : ℝ} {f g : ℕ → ℝ}

private theorem accumulate (m : ℕ)
    (h : ∀ n < depth t, BothWays (duration t (n+1))
      (node n : Fin m → ℤ) (node (n+1)) (f n) (g n))
    (he : BothWays (duration t (depth t)) (node (depth t) : Fin m → ℤ)
      site (f (depth t)) (g (depth t))) :
    BothWays t (fun _ : Fin m => 0) site
      (∑ n ∈ Finset.range (depth t+1), f n) (∑ n ∈ Finset.range (depth t+1), g n) := by
  have hl (n : ℕ) (hn : n ≤ depth t) :
      BothWays (t - duration t n) (fun _ : Fin m => 0) (node n)
        (∑ j ∈ Finset.range n, f j) (∑ j ∈ Finset.range n, g j) := by
    induction n with
    | zero =>
      simp only [duration,pow_zero,div_one,tsub_self,node_zero,Finset.range_zero,Finset.sum_empty]
      exact BothWays.zero _
    | succ n ih =>
      have hh := (ih (Nat.le_of_succ_le hn)).append (h _ hn)
      rw [duration_step] at hh
      rwa [Finset.sum_range_succ,Finset.sum_range_succ]
  have hh := (hl _ le_rfl).append he
  rw [tsub_add_cancel_of_le (duration_le _ _)] at hh
  rwa [Finset.sum_range_succ,Finset.sum_range_succ]

private theorem fan_step (ht : 1 ≤ t) (hC : 0 < C) (hm : (m : ℝ) ≤ 10 * spatialWidth t)
    (hcost : C * beta (duration t k) * (parameter u n)^p ≤ f n * (beta t * u^p))
    (hw : 1 ≤ spatialWidth (duration t k)) (hk : k ≤ n+1)
    (hpoint : ∀ x y : ℤ, |(y : ℝ)-x| ≤ 32 * spatialWidth (duration t k) →
      (clocks (duration t k)).real
        {ω | ¬Affordable (duration t k) x y (C * beta (duration t k) * (parameter u n)^p) ω}
        ≤ C * exp (-(parameter u n)))
    (X : Fin m → ℤ) (hcount : (pairCount (node n) X : ℝ) ≤ 40 * 4^n)
    (hx : ∀ i, |(X i : ℝ) - node n i| ≤ (m : ℝ)/2^n + 1) :
    BothWays (duration t k) (node n) X (f n * (beta t * u^p)) (failWeight C n * exp (-u)) := by
  rw [← fail_weight]
  apply BothWays.mono _ hcost le_rfl
  exact BothWays.of_pairs hcount (by positivity)
    (fun i => (hx i).trans (mesh_width (zero_lt_one.trans_le ht) hm hk hw)) hpoint

end Fan

open Fan

theorem NearUpper.fan (h : NearUpper) (hg : BetaGrowth) : FanTail := by
  obtain ⟨C,p,δ,hC,hp,hδ,hh⟩ := h
  obtain ⟨f,hfn,hfs,hf⟩ := cost_weights hg hC hp
  let A := max (∑' n, f n) (80*C)
  have hA : 0 < A := lt_max_of_lt_right (by positivity)
  refine ⟨A,p,δ/4,hA,hp,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,long_durations hh,
    long_durations (eventually_ge_atTop 1),long_durations
      ((spatialWidth_tendsto hg).eventually_ge_atTop 1),parameter_limit hδ]
    with t ht hh h₁ hw hl u hu hu' m hm
  have hstep (n k : ℕ) (hn : n ≤ Fan.depth t) (hk : k ≤ Fan.depth t)
      (h₀ : n ≤ k) (h₂ : k ≤ n+1) :=
    fan_step ht hC hm (hf t u hu n k h₀ (h₁ k hk)) (hw k hk) h₂
      (hh k hk _ (hu.trans (parameter_ge _ _)) (hl u hu' n hn k hk))
  let a := fun n => f n * (beta t * u^p)
  let b := fun n => failWeight C n * exp (-u)
  have hnodes (n : ℕ) (hn : n < Fan.depth t) :
      BothWays (duration t (n+1)) (node n : Fin m → ℤ) (node (n+1)) (a n) (b n) := by
    apply hstep n (n+1) hn.le hn (Nat.le_succ _) le_rfl _ _ (node_close n)
    apply le_trans (Nat.cast_le.mpr (nodes_count m n))
    push_cast
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have he := hstep (Fan.depth t) (Fan.depth t) le_rfl le_rfl le_rfl
    (Nat.le_succ _) site (site_count_bound _ hm) (site_close _)
  apply (accumulate m hnodes he).mono
  · unfold a
    rw [← Finset.sum_mul,mul_assoc A]
    have hb := beta_pos t
    have hu₀ := zero_lt_one.trans_le hu
    exact mul_le_mul_of_nonneg_right
      ((hfs.sum_le_tsum _ (fun i _ => hfn i)).trans (le_max_left _ _)) (by positivity)
  · unfold b
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ((fail_sum hC _).trans (le_max_right _ _)) (exp_pos _).le

end
end KPZ.Fields
