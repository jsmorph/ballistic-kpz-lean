module

public import KPZ.Encounter.Eligible

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration Fields
open Response.Diameter

variable {J : Prizes} {a S t N : ℝ≥0} {A : ℝ} {n R : ℕ} {z : ℤ}

def dividedPaths (J : Prizes) (a S N : ℝ≥0) (A E : ℝ) (z : ℤ) (R : ℕ) :=
  {ξ : Timeline | (∃ x w, Eligible J a N A x ξ ∧ FollowsFree a S N x ξ w ∧
    inside (window z R) x w ∧ speed*S-E ≤ score w) ∧
    ∃ y v, Eligible J a N A y ξ ∧ FollowsFree a S N y ξ v ∧
    ∀ i, visits y v i → i ∉ window z (2*R)}

theorem divided_limit (c : Code J) (hN : a+S ≤ N) (hS : S = n*t)
    (hA : 2*A+1 ≤ beta t/2) (z : ℤ) (R : ℕ) :
    ∀ᵐ ξ ∂process, ξ ∈ dividedPaths J a S N A (n*beta t) z R →
      ∀ᶠ B : Box in atTop, c.extend B (three B a (a+S) N ξ) ∈ divided B t n z R := by
  filter_upwards [c.through_path hN hA] with ξ h
  rintro ⟨⟨x,w,h₁,h₂,h₃,h₄⟩,y,v,h₅,h₆,h₇⟩
  filter_upwards [h _ _ h₁ h₂,h _ _ h₅ h₆,eventually_outside h₇] with B hx hy hv
  refine ⟨⟨x,w,hx,h₃,?_⟩,y,v,hy,hv⟩
  rw [hS,NNReal.coe_mul,NNReal.coe_natCast] at h₄
  linarith only [h₄]

theorem divided_bound (c : Code J) (ha : 0 < a) (haS : a < a+S) (hb : a+S ≤ N)
    (hS : S = n*t) (B : Box) {p : ℝ}
    (h : ∀ e : Ramp.Exterior, (Ramp.law B t n).real (e.separated B t n z R) ≤ p) :
    process.real {ξ | c.extend B (three B a (a+S) N ξ) ∈ divided B t n z R} ≤ p := by
  change process.real (three B a (a+S) N ⁻¹' (c.extend B ⁻¹' divided B t n z R)) ≤ p
  rw [(three_histories ha haS hb B).measureReal_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet,add_tsub_cancel_left,hS]
  apply triple_bound
  intro x y
  rw [← (joined_law B t n).measureReal_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  exact h ⟨0,c.v B++x,y⟩

theorem divided_paths (ha : AngularContraction) (hg : BetaGrowth) (hk : LocalKernel 0.99) :
    ∃ p : ℝ, ∃ L : ℕ, 0 < p ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ {n R : ℕ} {a S N : ℝ≥0} {A : ℝ}, 0 < n → 0 < a → a+S ≤ N → S = n*t →
      2*A+1 ≤ beta t/2 → (L+1)*cellSize t ≤ R → ∀ (J : Prizes) (z : ℤ),
        process.real (dividedPaths J a S N A (n*beta t) z R) ≤ Ramp.error t p n R L := by
  obtain ⟨p,L,hp,h⟩ := Force.separation ha hg hk
  refine ⟨p,L,hp,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t h ht n R a S N A hn ha hN hS hA hR J z
  have hs : 0 < S := hS.symm ▸ (by positivity : 0 < (n:ℝ≥0)*t)
  obtain ⟨c⟩ := has_code J
  refine eventual_bound (V := fun B => {ξ | c.extend B (three B a (a+S) N ξ) ∈ divided B t n z R})
    ?_ (divided_limit c hN hS hA z R)
  filter_upwards [eventually_ge_atTop (window z (2*R))] with B hB
  exact divided_bound c ha (lt_add_of_pos_right a hs) hN hS B (h (B := B) (z := z) hn hR hB)

end
end KPZ.Encounter
