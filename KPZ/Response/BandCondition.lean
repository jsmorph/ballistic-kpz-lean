module

public import KPZ.Response.AdditionTest
public import KPZ.Response.FreeDisjoint
public import KPZ.Response.ThresholdStep

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

variable {J : Type} [Fintype J] {z : J → ℤ} {c : ℤ} {D : Box} {R : ℕ}
    {s t H M η L : ℝ} {U : Set Input}

/-- The input test and the conditional output event of (enc-force). -/
structure Forcing (s t : ℝ) (D : Box) (c : ℤ) (R : ℕ) (z : J → ℤ) (U : Set Input)
    (H M η L : ℝ) where
  change : Addition (rectangle s t (window c R)) (high s t (window c R) H)
  density : (law.prod noiseLaw).map change.act ≤ ENNReal.ofReal (exp L) • law
  good : Set Input
  measurable : MeasurableSet good
  localTest : Depends (rectangle s t D) (change.passes good)
  test : law.real (change.passes good)ᶜ ≤ 4*η
  success : good ⊆ high s t (window c R) H ∩ Uᶜ ∩ (separated s t z R M)ᶜ

theorem force (hst : s ≤ t) (hc : window c R ⊆ D) (hz : ∀ j, window (z j) R ⊆ D)
    (hu : Depends (rectangle s t D) U)
    (hp : exp (-L) ≤ law.real (high s t (window c R) H))
    (hb : law.real U ≤ η * law.real (high s t (window c R) H))
    (hk : (Fintype.card J : ℝ)^2 * law.real (high s t (window c R) M)^2 ≤
      η * law.real (high s t (window c R) H)) :
    Nonempty (Forcing s t D c R z U H M η L) := by
  let A := high s t (window c R) H
  have h₀ := (exp_pos _).trans_le hp
  have ha : law A ≠ 0 := fun h => by
    change 0 < (law A).toReal at h₀
    rw [h,ENNReal.toReal_zero] at h₀
    exact lt_irrefl _ h₀
  obtain ⟨a⟩ := high_change hst ha
  obtain ⟨E,he,hm,hl,he'⟩ := separated_cover hst hz c M
  obtain ⟨V,hv,hm',hl',hv'⟩ := hu.cover
  let G := A ∩ Vᶜ ∩ Eᶜ
  have hg : MeasurableSet G := (high_measurable.inter hm'.compl).inter hm.compl
  have hd : Depends (rectangle s t D) G := fun _ _ h =>
    and_congr (and_congr (((high_depends hst).mono (rect_mono hc)) h)
      (not_congr (hl' h))) (not_congr (hl h))
  have hs : law.real (A ∩ Gᶜ) ≤ law.real A * (2*η) := by
    have h : A ∩ Gᶜ ⊆ V ∪ E := by
      intro x hx
      exact or_iff_not_imp_left.mpr fun hx' => by_contra fun h => hx.2 ⟨⟨hx.1,hx'⟩,h⟩
    apply (measureReal_mono h).trans
    apply (measureReal_union_le _ _).trans
    rw [show law.real V = law.real U from congrArg ENNReal.toReal hv']
    exact (add_le_add hb (he'.trans hk)).trans_eq (by unfold A; ring)
  have he'' : (law.real A)⁻¹ ≤ exp L := by
    rw [exp_neg] at hp
    exact inv_le_of_inv_le₀ (exp_pos _) hp
  refine ⟨a,(a.density ha).trans (Measure.le_iff'.mpr fun _ =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal he'') _),G,hg,a.passes_depends (rect_mono hc) hd,
    (a.test_bound high_measurable h₀ hg hs).trans_eq (by ring),?_⟩
  exact fun _ hx => ⟨⟨hx.1.1,fun h => hx.1.2 (hv h)⟩,fun h => hx.2 (he h)⟩

theorem force_eventually [Nonempty J] {C m W δ : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1) (hC : 0 < C) (hm : 0 < m) (hW : 0 < W)
    (hδ : 0 < δ) (B : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ {s t : ℝ} {D : Box} {c : ℤ} {R : ℕ} {z : J → ℤ} {U : Set Input},
      s ≤ t → window c R ⊆ D → (∀ j, window (z j) R ⊆ D) →
      Depends (rectangle s t D) U → law.real U ≤ exp (-((C+1)*k)) →
      ∀ A H : ℝ, 0 < A → W*(k:ℝ)^δ*A ≤ H →
      law.real (high s t (window c R) (B*A)) ≤ η/(Fintype.card J : ℝ)^2*exp (-1) →
      exp (-(C*k)) ≤ law.real (high s t (window c R) H) →
      ∃ h, B*A ≤ h ∧ h ≤ H ∧ Nonempty (Forcing s t D c R z U h (h-m*A) η (C*k)) := by
  have hJ : 1 ≤ (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  filter_upwards [threshold hJ hη hη' hC hm hW hδ B,
    tendsto_natCast_atTop_atTop.eventually
      (tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hη)]
    with k hk he s t D c R z U hst hc hz hu hb A H hA hH hs hl
  let p := fun h => law.real (high s t (window c R) h)
  have hp : Antitone p := fun _ _ h => measureReal_mono (high_antitone _ _ _ h)
  obtain ⟨h,h₁,h₂,h₃⟩ := hk A H hA hH p hp hs hl
  have h₄ := hl.trans (hp h₂)
  refine ⟨h,h₁,h₂,force hst hc hz hu h₄ (hb.trans ?_) h₃⟩
  rw [show -((C+1)*k) = -(k:ℝ) + -(C*k) by ring,exp_add]
  exact mul_le_mul he.le h₄ (exp_pos _).le hη.le

end Band

end Coordinates

end Response

end
end KPZ
