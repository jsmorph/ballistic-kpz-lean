module

public import KPZ.Lower.Extend

@[expose] public section

namespace KPZ.Lower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Realize

variable {U : Ultrafilter ℕ} {C : ℕ → Setup} {c : Setup}
  {J P B G : ℕ} {h K p ξ : ℝ}

theorem unfunded_bound (P : ℕ) (hp : 0 < p) :
    ∀ᶠ G : ℕ in atTop, ∀ c : Setup, ∀ x : Point,
      (inputs c.Λ).real {ω | unfunded c P G x ω} ≤ p := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (uniform_light P hp)
  filter_upwards [eventually_ge_atTop L,eventually_gt_atTop 0] with G hl hg
  intro c x
  apply (measureReal_mono _ (measure_ne_top _ _)).trans
    (hL (3*offset G) (by unfold offset; omega) c x)
  intro ω hω
  have h : funding P*G < 2*(2*joinBound P*totalLight c P x (3*offset G) ω) := hω
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(2*joinBound P) by have := joinBound_pos P; positivity)
  apply lt_of_le_of_lt _ ((h.trans_eq (mul_assoc _ _ _).symm))
  conv_rhs => rw [funding,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by have := joinBound_pos P; positivity)
  conv_rhs => rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (lightRate_pos P).le
  have hG : (1:ℝ) ≤ G := by exact_mod_cast hg
  simp only [offset,Nat.cast_mul,Nat.cast_ofNat]
  linarith

theorem pair_failure (hs : Spacing J P) (hK : Supports (U:Filter ℕ) C P h K)
    (B : ℕ) (hp : 0 < p) :
    ∀ᶠ G : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), ∀ x y : Point,
      (inputs (C n).Λ).real {ω | pairFail (C n) P B G h K x y ω} ≤ p := by
  filter_upwards [pair_bound hs hK (show 0 < size B by unfold size; omega) hp] with G hg
  filter_upwards [hg] with n hn
  intro x y
  by_cases hne : ∃ ω, pairFail (C n) P B G h K x y ω
  · obtain ⟨ω,h₁,h₂,h₃,_⟩ := hne
    apply (measureReal_mono _ (measure_ne_top _ _)).trans (hn _ _ h₁ h₂ h₃)
    exact fun _ he => he.2.2.2
  simp only [not_exists] at hne
  simp [hne,hp.le]

theorem union_finite {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : Finset ι) (E : ι → Set Ω) (he : ∀ i ∈ s, μ.real (E i) ≤ p) :
    μ.real (⋃ i ∈ s, E i) ≤ s.card*p := by
  apply (measureReal_biUnion_finset_le s E).trans
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul s _ p he

theorem grid_bound (hs : Spacing J P) (hK : Supports (U:Filter ℕ) C P h K)
    (B : ℕ) (hp : 0 < p) :
    ∀ᶠ G : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), ∀ z : Point,
      (inputs (C n).Λ).real {ω | failure (C n) P h K (loss P h K*G)
        ((C n).around z (B*G)) ω} ≤ p := by
  let S := Lattice.ball 0 B
  let V := S ×ˢ S
  let q := p / (S.card+V.card+1:ℝ)
  have hq : 0 < q := by unfold q; positivity
  have h₀ : S.card*q+V.card*q ≤ p := by
    have hq' : q*(S.card+V.card+1:ℝ) = p := div_mul_cancel₀ _ (by positivity)
    linarith only [hq,hq']
  filter_upwards [eventually_ge_atTop (P+1),unfunded_bound P hq,
    pair_failure hs hK B hq] with G hg hu hG
  filter_upwards [hG] with n hn
  intro z
  apply (measureReal_mono (failure_cover hs hg z) (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  exact (add_le_add (union_finite S _ (fun _ _ => hu _ _))
    (union_finite V _ (fun _ _ => hn _ _))).trans h₀

theorem failure_mono {S V : Set Vertex} {e f : ℝ} (hS : S ⊆ V) (he : f ≤ e) :
    {ω | failure c P h K e S ω} ⊆ {ω | failure c P h K f V ω} := by
  rintro ω ⟨x,y,a,b,q,w,ha,hb,hf,hw,hq⟩
  exact ⟨x,y,a,b,q,w,ha,hb,hf,fun _ hv => hS (hw _ hv),hq.trans_le (by gcongr)⟩

theorem local_lower (hs : Spacing J P) (hK : Supports (U:Filter ℕ) C P h K)
    (R : ℕ) (hx : 0 < ξ) (hp : 0 < p) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), ∀ z : Point,
      (inputs (C n).Λ).real {ω | failure (C n) P h K (ξ*T)
        ((C n).around z (R*T)) ω} ≤ p := by
  obtain ⟨D,hd,hD⟩ := ((eventually_gt_atTop 0).and
    (eventual_small (loss P h K) (half_pos hx))).exists
  obtain ⟨G,hG⟩ := eventually_atTop.mp (grid_bound hs hK (R*D) hp)
  filter_upwards [eventually_ge_atTop (G*D),eventual_small (loss P h K) (half_pos hx)]
    with T ht hT
  have hm := (Nat.le_div_iff_mul_le hd).mpr ht
  have hu : R*T ≤ R*D*(T/D+1) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left R (Nat.lt_mul_div_succ _ hd).le
  have he : loss P h K*↑(T/D+1) ≤ ξ*T := by
    rw [Nat.cast_add,Nat.cast_one]
    have hl : (D:ℝ)*↑(T/D) ≤ T := by exact_mod_cast Nat.mul_div_le T D
    linarith only [hT,mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (T/D)),
      mul_le_mul_of_nonneg_left hl hx.le]
  filter_upwards [hG (T/D+1) (by omega)] with n hn
  intro z
  exact (measureReal_mono (failure_mono (Setup.around_mono hu) he) (measure_ne_top _ _)).trans
    (hn z)

end
end KPZ.Lower
