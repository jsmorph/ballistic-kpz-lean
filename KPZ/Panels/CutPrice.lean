module

public import KPZ.Panels.CutLength
public import KPZ.Panels.LongPrice

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull

variable {J P : ℕ} {U : Ultrafilter ℕ} {C : ℕ → Setup}
  {κ K₀ h K ε η : ℝ} {B r : ℕ → ℕ} {L : ℝ}

theorem cut_error (c : Setup) (P r : ℕ) (h K : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ ω X a b, steps X → Ends c P r ω X N a b →
      h*displacement c X N-K*N ≤ payment c X N ω+ε/2*N →
      h*(Lower.space c b.point-Lower.space c a.point)-K*N ≤
        debit c X ω b-debit c X ω a+ε*N := by
  obtain ⟨D,_,hD⟩ := endpoints c
  let E := D*(r+1:ℝ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((|h| * (E+1)+E)/(ε/2)))] with N hN
  rintro ω X a b hx ⟨ha,hb,hr,hr'⟩ hq
  obtain ⟨hq',hs,_⟩ := hD X P ω N a b r hx ha hb hr hr'
  have hu : |(Lower.space c b.point-Lower.space c a.point)-displacement c X N| ≤ E+1 := by
    have h₁ := Lower.space_bounds c a.point
    have h₂ := Lower.space_bounds c b.point
    unfold E
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,abs_le.mp hs]
  have hv := mul_le_mul_of_nonneg_left hu (abs_nonneg h)
  rw [← abs_mul] at hv
  have he := (div_le_iff₀ (half_pos hε)).mp hN
  unfold E at he hv
  linarith only [hq,he,(abs_le.mp hv).2,(abs_le.mp hq').2]

theorem long_price_cuts (hs : Spacing J P) (hκ : 0 < κ)
    (h₀ : Supports (U:Filter ℕ) C P κ K₀) (hK : Supports (U:Filter ℕ) C P h K)
    (X : ℕ → ℕ → Inputs → ℤ → ℤ)
    (he : ∀ η > (0:ℝ), ∀ᶠ n in (U:Filter ℕ), ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | ¬ (steps (X n N ω) ∧
        (atRow (C n) (X n N ω) 0).natAbs ≤ B n ∧ ∃ a b,
          Ends (C n) P (r n) ω (X n N ω) N a b ∧
          debit (C n) (X n N ω) ω b-debit (C n) (X n N ω) ω a ≤ L*N)} ≤ η)
    (ht : Trace.SmallTail (U:Filter ℕ) (fun n => inputs (C n).Λ)
      (fun n => (C n).saving P (radius P))
      (fun n N ω => trace (C n) (X n N ω) N (4*J)))
    (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in (U:Filter ℕ), ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | ¬ ∀ a b, Ends (C n) P (r n) ω (X n N ω) N a b →
        h*(Lower.space (C n) b.point-Lower.space (C n) a.point)-K*N ≤
          debit (C n) (X n N ω) ω b-debit (C n) (X n N ω) ω a+ε*N} ≤ η := by
  have hp : ∀ η > (0:ℝ), ∀ᶠ n in (U:Filter ℕ), ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | ¬ Eligible (C n) (B n) (L+1) N ω (X n N ω)} ≤ η := by
    intro η hη
    filter_upwards [he η hη] with n hn
    filter_upwards [hn,payment_from_cuts (C n) P (r n) L] with N hN hN'
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hN
    rintro ω hω ⟨hx,hx₀,a,b,⟨ha,hb,hl,hr⟩,hq⟩
    exact hω ⟨hx,hx₀,hN' _ ω _ _ hx ha hb hl hr hq⟩
  filter_upwards [long_price hs hκ h₀ hK X hp ht (half_pos hε) (half_pos hη),
    hp _ (half_pos hη)] with n hn hn'
  filter_upwards [hn,hn',cut_error (C n) P (r n) h K hε] with N hN hN' hcut
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hN hN').trans_eq (add_halves _)))
  intro ω hω
  by_contra hv
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,not_lt] at hv
  exact hω (fun a b hab => hcut ω _ a b hv.2.1 hab hv.1)

end
end KPZ.Panels
