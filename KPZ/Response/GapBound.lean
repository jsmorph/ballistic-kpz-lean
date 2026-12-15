module

public import KPZ.Response.Gap

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks Intervals

namespace Experiment

variable {e : Experiment κ} {x : ℤ} {ω : Slice} {b a : ℝ} {L c : ℕ}

theorem offer_support (hA : e.A.Fits c) (hB : e.B.Fits c) (h : Tame L ω)
    (hx : (e.offer b x ω).Active) : x.natAbs ≤ 2*c + L := by
  rcases active_iff.mp hx with hl|hr
  · exact hA.support h hl
  · exact hB.support h hr

theorem offer_bound (hA : e.A.Fits c) (hB : e.B.Fits c) (hb : |b| ≤ c)
    (h : Tame L ω) (hx : (e.offer b x ω).value = ↑a) :
    -2*(c:ℝ) ≤ a ∧ a ≤ 3*(c:ℝ) + L := by
  rw [offer,Offer.value] at hx
  rcases max_choice (e.A.arrive x ω) (e.B.arrive x ω + ↑b) with hl|hr
  · rw [hl] at hx
    obtain ⟨h₁,h₂⟩ := hA.bound h hx
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) c]
  · rw [hr] at hx
    cases hv : e.B.arrive x ω using WithBot.recBotCoe with
    | bot => simp [hv] at hx
    | coe v =>
      rw [hv,← WithBot.coe_add,WithBot.coe_eq_coe] at hx
      obtain ⟨h₁,h₂⟩ := hB.bound h hv
      obtain ⟨h₃,h₄⟩ := abs_le.mp hb
      constructor <;> linarith

theorem G_bound (hc : 1 ≤ c) (hA : e.A.Fits c) (hB : e.B.Fits c) (hb : |b| ≤ c)
    (p : Slices) (h₁ : Tame L p.1) (h₂ : Tame L p.2) :
    |e.G b p| ≤ 8*((c:ℝ) + L) := by
  obtain ⟨x,hx,hg⟩ := e.G_attained b h₁.finite
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hx
  obtain ⟨ha₁,ha₂⟩ := offer_bound hA hB hb h₁ ha.symm
  let y := (e.offer b x p.1).target x
  have hy : y.natAbs ≤ 2*c + L + 1 := by
    have := offer_support hA hB h₁ hx
    have := (e.offer b x p.1).target_le x
    unfold y
    omega
  have hseed : flatLevel y p.2 ≤ 2*(c:ℝ) + 2*L + 1 := by
    have := h₂.seed_le y
    unfold flatLevel
    exact_mod_cast (show seed y p.2 ≤ 2*c + 2*L + 1 by omega)
  rw [candidate,Offer.payoff,← ha,← WithBot.coe_add,WithBot.coe_eq_coe] at hg
  change a + flatLevel y p.2 = e.G b p at hg
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have hn : 0 ≤ flatLevel y p.2 := Nat.cast_nonneg _
  rw [← hg,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) L]

theorem G_local (hc : 1 ≤ c) (hA : e.A.Fits c) (hB : e.B.Fits c) (b : ℝ)
    (h : Tame L ω) : Local ω (window 0 (8*(c+L))) (e.G b) := by
  intro p hp
  have ⟨h₁,h₂⟩ := h.split hp
  let D := 8*(c+L)
  let B := window 0 D
  have he (x : ℤ) : e.offer b x (slab (p.1 B)) = e.offer b x p.1 := by
    have hD : 2*c + L ≤ D := by unfold D; omega
    unfold offer
    rw [hA.localize h₁ x hD,hB.localize h₁ x hD]
  have he' (x : ℤ) : e.candidate b x p = e.candidate b x (slab (p.1 B),slab (p.2 B)) := by
    simp only [candidate,he]
    by_cases hx : (e.offer b x p.1).Active
    · have hD : 2*((e.offer b x p.1).target x).natAbs + L ≤ D := by
        have := offer_support hA hB h₁ hx
        have := (e.offer b x p.1).target_le x
        unfold D
        omega
      simp only [Offer.payoff,flatLevel,h₂.seed_local hD,B]
    · rw [Offer.inactive_payoff hx,Offer.inactive_payoff hx]
  exact congrArg (WithBot.unbotD 0) (iSup_congr he')

theorem G_controlled (e : Experiment κ) (b : ℝ) : ∃ c, Controlled (e.G b) c := by
  obtain ⟨c,hc,hA,hB,hb⟩ := ((eventually_ge_atTop 1).and
    (e.A.fits_eventually.and (e.B.fits_eventually.and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |b|))))).exists
  exact ⟨c,e.G_measurable b,hc,fun _ _ h => G_local hc hA hB b h,
    fun _ p => G_bound hc hA hB hb p⟩

end Experiment

end Response

end
end KPZ
