module

public import KPZ.Encounter.Eligible

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration Fields
open Response.Diameter

variable {a S t N : ℝ≥0} {A : ℝ} {n R : ℕ} {z : ℤ}

def dividedPaths (J : Prizes) (a S N : ℝ≥0) (A E : ℝ) (z : ℤ) (R : ℕ) :=
  {ξ : Timeline | (∃ x w, Eligible J a N A x ξ ∧ FollowsFree a S N x ξ w ∧
    inside (window z R) x w ∧ speed*S-E ≤ score w) ∧
    ∃ y v, Eligible J a N A y ξ ∧ FollowsFree a S N y ξ v ∧
    ∀ i, visits y v i → i ∉ window z (2*R)}

def divided (J : Prizes) (B : Box) (t : ℝ≥0) (n : ℕ) (z : ℤ) (R : ℕ) :=
  {r : Triple | (∃ x w, through J r (beta t) x w ∧ inside (window z R) x w ∧
    (n:ℝ)*(speed*t-beta t) ≤ score w) ∧
    ∃ y v, through J r (beta t) y v ∧ inside (B \ window z (2*R)) y v}

theorem divided_limit (J : Prizes) (hN : a+S ≤ N) (hS : S = n*t)
    (hA : A ≤ beta t/2) (z : ℤ) (R : ℕ) :
    ∀ᵐ ξ ∂process, ξ ∈ dividedPaths J a S N A (n*beta t) z R →
      ∀ᶠ B : Box in atTop, three B a (a+S) N ξ ∈ divided J B t n z R := by
  filter_upwards [through_path J hN hA] with ξ h
  rintro ⟨⟨x,w,h₁,h₂,h₃,h₄⟩,y,v,h₅,h₆,h₇⟩
  filter_upwards [h _ _ h₁ h₂,h _ _ h₅ h₆,eventually_outside h₇] with B hx hy hv
  refine ⟨⟨x,w,hx,h₃,?_⟩,y,v,hy,hv⟩
  rw [hS,NNReal.coe_mul,NNReal.coe_natCast] at h₄
  linarith only [h₄]

theorem divided_bound (J : Prizes) (ha : 0 < a) (haS : a < a+S) (hb : a+S ≤ N)
    (hS : S = n*t) (B : Box) {p : ℝ}
    (h : ∀ e : Ramp.Prices, (Ramp.law B t n).real (e.separated B t n z R) ≤ p) :
    process.real {ξ | three B a (a+S) N ξ ∈ divided J B t n z R} ≤ p := by
  change process.real (three B a (a+S) N ⁻¹' divided J B t n z R) ≤ p
  rw [(three_histories ha haS hb B).measureReal_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet,add_tsub_cancel_left,hS]
  apply triple_bound
  intro x y
  rw [← (joined_law B t n).measureReal_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  exact h ((prices J).sub x y)

theorem divided_paths (ha : AngularContraction) (hg : BetaGrowth) (hk : LocalKernel 0.99) :
    ∃ p : ℝ, ∃ L : ℕ, 0 < p ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ {n R : ℕ} {a S N : ℝ≥0} {A : ℝ}, 0 < n → 0 < a → a+S ≤ N → S = n*t →
      A ≤ beta t/2 → (L+1)*cellSize t ≤ R → ∀ (J : Prizes) (z : ℤ),
        process.real (dividedPaths J a S N A (n*beta t) z R) ≤ Ramp.error t p n R L := by
  obtain ⟨D,hD,h⟩ := Ramp.priced_paths hg hk
  obtain ⟨p,L,hp,hh⟩ := Force.available ha hg hk hD
  refine ⟨p,L,hp,?_⟩
  filter_upwards [h,hh,eventually_gt_atTop 0] with t h hh ht n R a S N A hn ha hN hS hA hR J z
  have hs : 0 < S := hS.symm ▸ (by positivity : 0 < (n:ℝ≥0)*t)
  refine eventual_bound (V := fun B => {ξ | three B a (a+S) N ξ ∈ divided J B t n z R})
    ?_ (divided_limit J hN hS hA z R)
  filter_upwards [eventually_ge_atTop (window z (2*R))] with B hB
  exact divided_bound J ha (lt_add_of_pos_right a hs) hN hS B (h (B := B) (z := z) hp hn hR hB hh)

end
end KPZ.Encounter
