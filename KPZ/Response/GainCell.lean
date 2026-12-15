module

public import KPZ.Response.GainPath
public import KPZ.Response.CellTilt

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

namespace Force

variable {t : ℝ≥0} {p C A B : ℝ}

def allPairs (J K : Box) (A : ℝ) : Set Slice :=
  {ω | ∀ x ∈ J, ∀ y ∈ K, ω ∈ reach x y A}

theorem measurable_allPairs (J K : Box) (A : ℝ) : MeasurableSet (allPairs J K A) := by
  simp only [allPairs,Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurable_reach _ _ _

theorem lower_by_failure {U V : Set Slice} (h : Uᶜ ≤ᵐ[clocks t] V)
    (hU : MeasurableSet U) (hp : (clocks t).real V ≤ p) :
    1-p ≤ (clocks t).real U := by
  have hh := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)).trans hp
  change (clocks t).real Uᶜ ≤ p at hh
  rw [probReal_compl_eq_one_sub hU] at hh
  linarith only [hh]

theorem local_error (hk : LocalKernel 0.99) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ j : ℤ,
      (clocks t).real {ω | ¬cellAccurate t 0.99 (C*beta t) j ω} ≤ p := by
  obtain ⟨C,r,b,hC,_,hb,h⟩ := hk
  have hu' := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at hu'
  obtain ⟨u,hu,hu'⟩ := ((eventually_ge_atTop 1).and
    (hu'.eventually (gt_mem_nhds hp))).exists
  have hu₀ := zero_lt_one.trans_le hu
  have ht := (tendsto_rpow_atTop hb).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  refine ⟨C*u^r,by positivity,?_⟩
  filter_upwards [h,ht.eventually_ge_atTop u] with t h hu'' j
  rw [mul_right_comm C]
  exact (cellAccurate_failure_le _ _ _ _).trans ((h u hu hu'').trans hu'.le)

theorem translated_cell (m : ℕ) (j : ℤ) (A : ℝ) (t : ℝ≥0) :
    (clocks t).real (allPairs (cell m 0) (cell m 0) A) ≤
      (clocks t).real (allPairs (cell m j) (cell m j) A) := by
  let a := j * (m:ℤ)
  have hh (x : ℤ) (hx : x ∈ cell m j) : x-a ∈ cell m 0 := by
    simp only [cell,Finset.mem_Ico,zero_mul,zero_add] at hx ⊢
    unfold a
    omega
  rw [← (relabel_clocks (Equiv.addRight (-a)) t).measureReal_preimage
    (measurable_allPairs (cell m j) (cell m j) A).nullMeasurableSet]
  refine measureReal_mono ?_
  intro ω hω x hx y hy
  simpa only [sub_add_cancel] using translated (hω _ (hh x hx) _ (hh y hy)) a

theorem cheap_cell (hk : LocalKernel 0.99) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ j : ℤ,
      1/2 ≤ (clocks t).real (allPairs (cell (cellSize t) j) (cell (cellSize t) j)
        (speed*t - C*beta t)) := by
  obtain ⟨C,hC,h⟩ := local_error hk (by norm_num : (0:ℝ)<1/2)
  refine ⟨2+C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,Fields.angle_small] with t he ht ha j
  apply le_trans _ (translated_cell _ _ _ _)
  rw [show (1:ℝ)/2 = 1-1/2 by norm_num]
  apply lower_by_failure _ (measurable_allPairs _ _ _) (he 0)
  filter_upwards [clocks_consistent t,finite_depth t] with ω hc hd
  intro hn hg
  apply hn
  intro x hx y hy
  obtain ⟨k,hk,hl⟩ := Fields.cheap_of_accurate ht ha hg x hx y hy
  exact of_score hc (hd x) hk (by linarith only [hl])

def reachesCell (m : ℕ) (j : ℤ) (A : ℝ) : Set Slice :=
  {ω | ∃ x ∈ cell m j, ω ∈ reach 0 x A}

theorem anchor {s : ℝ≥0} {m : ℕ} {j : ℤ} {H : ℝ} (hm : 0 < m) (hp : 0 ≤ p)
    (hh : p ≤ (clocks t).real (reachesCell m j A))
    (ha : 1/2 ≤ (clocks s).real (allPairs (cell m j) (cell m j) B))
    (hc : H ≤ A+B) : p*(1/2) ≤ (clocks (t+s)).real (reach 0 (j*m) H) := by
  have h₀ : j*m ∈ cell m j := by simp [cell,hm]
  apply product_bound (measurable_reach _ _ _) hp (by norm_num) hh ha
  rintro ω ⟨x,hx,h⟩ η hη
  exact concatenate h (hη x hx _ h₀) hc

theorem bridge {s : ℝ≥0} {J : Box} {H : ℝ} (hp : 0 ≤ p)
    (hs : 1/2 ≤ (clocks s).real (allPairs J J A))
    (ht : p ≤ (clocks t).real (reach 0 0 B)) (h₀ : 0 ∈ J)
    (hc : H ≤ A+B+A) :
    1/2*p*(1/2) ≤ (clocks (s+t+s)).real (allPairs J J H) := by
  have h : (1:ℝ)/2*p ≤ (clocks (s+t)).real (allPairs J {0} (A+B)) := by
    apply product_bound (measurable_allPairs _ _ _) (by norm_num) hp hs ht
    intro ω hω η hη x hx y hy
    rw [Finset.mem_singleton.mp hy]
    exact concatenate (hω x hx _ h₀) hη le_rfl
  apply product_bound (measurable_allPairs _ _ _) (by positivity) (by norm_num) h hs
  intro ω hω η hη x hx y hy
  exact concatenate (hω x hx _ (Finset.mem_singleton_self _)) (hη _ h₀ y hy) hc

end Force

end Response

end
end KPZ
