module

public import KPZ.PressureBlocks.Ordered
public import KPZ.Witness.Refine

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Witness
open scoped Witness

variable {f g : History → ℝ≥0∞}

theorem split_flatten {rs : List History} {p q : History} (hs : ∀ r ∈ rs, r.length ≤ 1)
    (h : rs.flatten = p++q) :
    ∃ u v : List History, rs = u++v ∧ u.flatten = p ∧ v.flatten = q := by
  induction rs generalizing p with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp (Eq.symm h)
    exact ⟨[],[],rfl,rfl,rfl⟩
  | cons r t ih =>
    have hr := hs r List.mem_cons_self
    have hs' : ∀ s ∈ t, s.length ≤ 1 := fun s hh => hs s (List.mem_cons_of_mem _ hh)
    rw [List.flatten_cons] at h
    cases p with
    | nil => exact ⟨[],r::t,rfl,rfl,h⟩
    | cons x p =>
      cases r with
      | nil =>
        obtain ⟨u,v,ht,hu,hv⟩ := ih (p := x::p) hs' h
        exact ⟨[]::u,v,by simp [ht],hu,hv⟩
      | cons y r =>
        obtain rfl : r = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at hr;omega)
        obtain ⟨rfl,hh⟩ := List.cons.inj h
        obtain ⟨u,v,ht,hu,hv⟩ := ih (p := p) hs' hh
        exact ⟨[y]::u,v,by simp [ht],by simp [hu],hv⟩

theorem small_peak {rs : List History} (h : ∀ r ∈ rs, r.length ≤ 1) :
    peak split f g rs.flatten ≤ peak split (f ∘ List.flatten) (g ∘ List.flatten) rs := by
  apply peak_le
  intro p q hp
  obtain ⟨u,v,he,rfl,rfl⟩ := split_flatten h hp
  exact le_peak (f ∘ List.flatten) (g ∘ List.flatten) (show split rs u v from he)

theorem small_budget (B : Box) (k : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ (k:ℝ≥0∞) * ticks (historyLaw B (d:ℝ≥0)⁻¹) d
      {rs | ¬∀ r ∈ rs, r.length ≤ 1} ≤ ε := by
  have hp := NNReal.coe_pos.mpr hε
  obtain ⟨d,hd⟩ := exists_nat_gt ((k:ℝ)*B.card^2/(ε:ℝ))
  have hd' : 0 < (d:ℝ) := lt_of_le_of_lt (by positivity) hd
  refine ⟨d,by exact_mod_cast hd',?_⟩
  let μ := ticks (historyLaw B (d:ℝ≥0)⁻¹) d
  let E := {rs : List History | ¬∀ r ∈ rs, r.length ≤ 1}
  have hb : μ.real E ≤ (B.card:ℝ)^2/d := by
    apply (multiple_bound B (d:ℝ≥0)⁻¹ d).trans
    rw [NNReal.coe_inv,NNReal.coe_natCast]
    exact le_of_eq (by field_simp)
  have hh := (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k)).trans
    (show (k:ℝ)*((B.card:ℝ)^2/d) ≤ ε by
      rw [← mul_div_assoc,div_le_iff₀ hd',mul_comm (ε:ℝ)]
      exact (div_le_iff₀ hp).mp hd.le)
  have h := ENNReal.ofReal_le_ofReal hh
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ofReal_measureReal,ENNReal.ofReal_coe_nnreal] at h
  exact h

theorem ring_product (B : Box) (hf : Increasing f) (hg : Increasing g) :
    (∫⁻ r, peak split f g r ∂historyLaw B 1) ≤
      (∫⁻ r, f r ∂historyLaw B 1) * (∫⁻ r, g r ∂historyLaw B 1) := by
  let H (k : ℕ) (r : History) := (k:ℝ≥0∞) ⊓ peak split f g r
  have he (r : History) : peak split f g r = ⨆ k, H k r := by
    rw [show (⨆ k, H k r) = (⨆ k : ℕ, (k:ℝ≥0∞)) ⊓ peak split f g r from
      (iSup_inf_eq _ _).symm,ENNReal.iSup_natCast,top_inf_eq]
  have hm : Monotone H := fun _ _ hk _ => inf_le_inf (Nat.cast_le.mpr hk) le_rfl
  simp_rw [he]
  rw [lintegral_iSup (fun _ => .of_discrete) hm]
  apply iSup_le
  intro k
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨d,hd,hb⟩ := small_budget B k hε
  let μ := historyLaw B (d:ℝ≥0)⁻¹
  let E := {rs : List History | ¬∀ r ∈ rs, r.length ≤ 1}
  have hl := flatten_ticks (d:ℝ≥0)⁻¹ d B
  rw [mul_inv_cancel₀ (by positivity)] at hl
  let F := f ∘ List.flatten
  let G := g ∘ List.flatten
  have hF : Increasing F := fun _ _ h => hf h.flatten
  have hG : Increasing G := fun _ _ h => hg h.flatten
  rw [← hl.lintegral_comp (f := H k) .of_discrete,← hl.lintegral_comp (f := f) .of_discrete,
    ← hl.lintegral_comp (f := g) .of_discrete]
  apply le_trans (b := ∫⁻ rs, peak split F G rs + E.indicator (fun _ => (k:ℝ≥0∞)) rs
    ∂ticks μ d)
  · apply lintegral_mono
    intro rs
    change H k rs.flatten ≤ peak split F G rs + E.indicator (fun _ => (k:ℝ≥0∞)) rs
    by_cases h : rs ∈ E
    · rw [Set.indicator_of_mem h]
      exact inf_le_left.trans (le_add_of_nonneg_left bot_le)
    exact inf_le_right.trans ((small_peak (not_not.mp h)).trans (le_add_of_nonneg_right bot_le))
  rw [lintegral_add_left Measurable.of_discrete,lintegral_indicator_const MeasurableSet.of_discrete]
  exact add_le_add (split_product μ d hF hG) hb

end
end KPZ.PressureBlocks
