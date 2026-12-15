module

public import KPZ.Reference.Convergence

@[expose] public section

namespace KPZ.Horizon

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference
open Profiles KPZDirectedLandscape Intrinsic Drift Set

theorem moving_supremum {S : ℕ → Set ℤ} {T : Set ℝ} {X : ℕ → Row}
    {f : ℕ → Row} {g : ℝ → ℝ} {u : ℕ → ℝ} {v : ℝ}
    (hu : ∀ᶠ n in atTop, ∀ r, u n ≤ r ↔ ∀ i ∈ S n, f n i ≤ r)
    (hv : ∀ r, v ≤ r ↔ ∀ x ∈ T, g x ≤ r)
    (hl : ∀ x ∈ T, ∃ i : ℕ → ℤ, (∀ᶠ n in atTop, i n ∈ S n) ∧
      Tendsto (fun n => X n (i n)) atTop (𝓝 x))
    (hc : ∀ r : ℝ, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ i ∈ S n, r < f n i → |X n i| ≤ R)
    (ht : ∀ (k : ℕ → ℕ) (i : ℕ → ℤ) (x : ℝ), Tendsto k atTop atTop →
      (∀ᶠ j in atTop, i j ∈ S (k j)) → Tendsto (fun j => X (k j) (i j)) atTop (𝓝 x) →
      x ∈ T ∧ Tendsto (fun j => f (k j) (i j)) atTop (𝓝 (g x))) :
    Tendsto u atTop (𝓝 v) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr => ?_⟩
  · have he := mt (hv r).mpr hr.not_ge
    push Not at he
    obtain ⟨x,hx,hg⟩ := he
    obtain ⟨i,hi,hi'⟩ := hl x hx
    have h := (ht id i x tendsto_id hi hi').2
    filter_upwards [hu,hi,h.eventually_const_lt hg] with n hn hin hn'
    exact hn'.trans_le (((hn _).mp le_rfl) _ hin)
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  obtain ⟨R,hR⟩ := hc s
  by_contra hh
  rw [not_eventually] at hh
  have he : ∃ᶠ n in atTop, ∃ i ∈ S n, s < f n i ∧ |X n i| ≤ R := by
    refine (hh.and_eventually (hu.and hR)).mono ?_
    rintro n ⟨hn,hn',hb⟩
    have hl := mt (hn' s).mpr (hs'.trans_le (not_lt.mp hn)).not_ge
    push Not at hl
    obtain ⟨i,hi,h⟩ := hl
    exact ⟨i,hi,h,hb i hi h⟩
  obtain ⟨k,hk,he⟩ := extraction_of_frequently_atTop he
  choose i hi hs₀ hi' using he
  obtain ⟨x,_,j,hj,hx⟩ := (isCompact_Icc (a := -R) (b := R)).tendsto_subseq
    (x := fun n => X (k n) (i n)) (fun n => abs_le.mp (hi' n))
  obtain ⟨hx',ht'⟩ := ht (k ∘ j) (i ∘ j) x (hk.comp hj).tendsto_atTop
    (Eventually.of_forall fun n => hi (j n)) hx
  have hle := ((hv _).mp le_rfl) x hx'
  obtain ⟨n,hn⟩ := (ht'.eventually_lt_const (hle.trans_lt hs)).exists
  exact hn.not_ge (hs₀ (j n)).le

end
end KPZ.Horizon
