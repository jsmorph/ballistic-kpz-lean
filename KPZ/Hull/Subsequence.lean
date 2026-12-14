module

public import KPZ.Hull.Roads

@[expose] public section

namespace KPZ.Hull

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Set

variable {U : Ultrafilter ℕ}

theorem subsequence {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop)
    {ι : Type*} [Countable ι] {P : ι → ℕ → Prop} (hp : ∀ i, ∀ᶠ n in F, P i n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∀ᶠ m in atTop, P i (φ m) := by
  obtain ⟨k,hk⟩ := Countable.exists_injective_nat ι
  have he (m l : ℕ) : ∃ n, l < n ∧ ∀ i, k i ≤ m → P i n := by
    have hi := (finite_Iic m).preimage hk.injOn
    have ha := (eventually_all_finite (l := F) (p := P) hi).mpr (fun i _ => hp i)
    exact (((eventually_gt_atTop l).filter_mono hF).and ha).exists
  choose f hf hg using he
  let φ : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (f 0 0) (fun m n => f (m+1) n)
  refine ⟨φ,strictMono_nat_of_lt_succ (fun m => hf _ (φ m)),?_⟩
  intro i
  filter_upwards [eventually_ge_atTop (k i)] with m hm
  cases m with
  | zero => exact hg _ _ i hm
  | succ m => exact hg _ (φ m) i hm

theorem mesh_limit {x : ℕ → ℝ} {r : ℝ} (hx : ∀ᶠ n in (U:Filter ℕ), |x n| ≤ r) :
    ∃ u, |u| ≤ r ∧ Tendsto x (U:Filter ℕ) (𝓝 u) := by
  have h : ↑(U.map x) ≤ 𝓟 (Icc (-r) r) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact hx.mono (fun _ hn => abs_le.mp hn)
  obtain ⟨u,hu,ht⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
  rw [Ultrafilter.coe_map] at ht
  exact ⟨u,abs_le.mpr hu,ht⟩

theorem two_limits {x : ℕ → ℕ → ℝ} {B : ℕ → ℕ → Prop} {r : ℝ}
    (h : ∃ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), B T n ∧ |x T n| ≤ r) :
    ∃ u, |u| ≤ r ∧ ∀ ε : ℝ, 0 < ε →
      ∃ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), B T n ∧ |x T n-u| < ε := by
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop h
  choose y hy hy' using fun m => mesh_limit ((h m).mono fun _ hm => hm.2)
  obtain ⟨u,hu,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq
    (x := y) (fun m => abs_le.mp (hy m))
  refine ⟨u,abs_le.mpr hu,fun ε he => ?_⟩
  apply (hφ.tendsto_atTop.comp hψ.tendsto_atTop).frequently
  apply Eventually.frequently
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos he)] with k hk
  filter_upwards [h (ψ k),Metric.tendsto_nhds.mp (hy' (ψ k)) _ (half_pos he)] with n hn hn'
  refine ⟨hn.1,?_⟩
  simp only [Function.comp_apply,Real.dist_eq] at hk hn' ⊢
  exact (abs_sub_le _ (y (ψ k)) _).trans_lt (by linarith only [hk,hn'])

end
end KPZ.Hull
