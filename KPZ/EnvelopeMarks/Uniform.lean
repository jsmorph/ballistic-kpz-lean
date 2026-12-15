module

public import KPZ.EnvelopeMarks.Sides

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

open Fields.Contact Comparison.Endpoint

variable {α b C H D K : ℝ} {z : ℤ} {ω : Slice}

def Bin (α ξ b : ℝ) (t : ℝ≥0) (C K p u : ℝ) (ω : Slice) : Prop :=
  ∀ x y : ℤ, |(x:ℝ)| ≤ radius α t → |(y:ℝ)-x| ≤ b*t →
    B t (y-x)/C - C*u*realScale α t ≤ Q0 t x y ω ∧
    |Q0 t x y ω-B t (y-x)| ≤ K*(u+charge α t (y-x))^p*weight α ξ t (y-x)

def Witness (α ξ b : ℝ) (t : ℝ≥0) (C K p u : ℝ) (z : ℤ) (ω : Slice) : Prop :=
  Bin α ξ b t C K p u ω ∧
    (|(z:ℝ)| ≤ b*t → |Q0 t 0 z ω - B t z| ≤ K*u^p*weight α ξ t z)

theorem Witness.mono {A : ℝ} (h : Rates α ξ) (hg : Witness α ξ b t C K p u z ω)
    (hK : 1 ≤ K) (hK' : K ≤ A) (hp : 1 ≤ p) (hu : 1 ≤ u) :
    Witness α ξ b t C A p u z ω := by
  refine ⟨fun x y hx hy => ?_,fun hz =>
    (hg.2 hz).trans (weaken h hK hK' hp le_rfl hu le_rfl _)⟩
  obtain ⟨hl,hh⟩ := hg.1 x y hx hy
  exact ⟨hl,hh.trans (weaken h hK hK' hp le_rfl
    (hu.trans (le_add_of_nonneg_right (charge_nonneg _ _ _))) le_rfl _)⟩

private theorem large (h : Rates α ξ) (hb : b < 1) (hC : 1 ≤ C)
    (hc : ∀ t : ℝ≥0, 1 ≤ t → ∀ u : ℝ, 1 ≤ u →
      (clocks t).real {ω | ¬Cheap α t C u ω} ≤ H*exp (-u)) :
    ∃ K p D : ℝ, 1 ≤ K ∧ 1 ≤ p ∧ H ≤ D ∧
      ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → ∀ z : ℤ,
        Except (clocks t) (D*exp (-u)) (Witness α ξ b t C K p u z) := by
  obtain ⟨J,r,A,hJ,hr,hA,hi⟩ := h.inner_tail hC
  obtain ⟨L,s,hL,hs,ho⟩ := h.far_tail hb hC
  obtain ⟨N,q,hN,hq,hf⟩ := h.fixed_tail
  let K := max (max J L) N
  let p := max (max r s) q
  have hj : J ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hl : L ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hn : N ≤ K := le_max_right _ _
  have hr' : r ≤ p := (le_max_left _ _).trans (le_max_left _ _)
  have hs' : s ≤ p := (le_max_right _ _).trans (le_max_left _ _)
  have hq' : q ≤ p := le_max_right _ _
  refine ⟨K,p,H+A+30+10,hJ.trans hj,hr.trans hr',by linarith,?_⟩
  filter_upwards [hi,ho,hf,eventually_ge_atTop 1] with t hi ho hf ht u hu z
  have he : Except (clocks t) (H*exp (-u)) (Cheap α t C u) := hc t ht u hu
  have hi' : Except (clocks t) (A*exp (-u))
      (fun ω => Cheap α t C u ω → Inner α ξ t J r u ω) := hi _ hu
  rw [add_mul,add_mul,add_mul]
  apply (((he.and hi').and (ho u hu)).and (hf u hu z)).imp
  rintro ω ⟨⟨⟨hc,hi⟩,ho⟩,hf⟩
  have hm := mul_le_of_le_one_left t.coe_nonneg hb.le
  constructor
  · intro x y hx hy
    refine ⟨hc x y hx (hy.trans hm),?_⟩
    have hh := le_add_of_nonneg_right (a := u) (charge_nonneg α t (y-x))
    rcases le_total |(y:ℝ)-x| ((t:ℝ)/2) with hz|hz
    · exact (hi hc x y hx hz).trans (weaken h hJ hj hr hr' (hu.trans hh) le_rfl _)
    exact (ho hc x y hx hz hy).trans (weaken h hL hl hs hs' hu hh _)
  intro hz
  rcases le_total |(z:ℝ)| ((t:ℝ)/2) with hl'|hl'
  · exact (hf hl').trans (weaken h hN hn hq hq' hu le_rfl _)
  have hw := ho hc 0 z (by simpa using radius_nonneg α t) (by simpa using hl') (by simpa using hz)
  rw [sub_zero] at hw
  exact hw.trans (weaken h hL hl hs hs' hu le_rfl _)

theorem Rates.uniform (h : Rates α ξ) (hb : b < 1) :
    ∃ C K p D : ℝ, 1 ≤ C ∧ 1 ≤ K ∧ 1 ≤ p ∧ 1 ≤ D ∧
      ∀ t : ℝ≥0, 1 ≤ t → ∀ u : ℝ, 1 ≤ u → ∀ z : ℤ,
        Except (clocks t) (D*exp (-u)) (Witness α ξ b t C K p u z) := by
  obtain ⟨C,H,hC,hH,hc⟩ := h.cheap
  obtain ⟨K,p,D,hK,hp,hD,hw⟩ := large h hb hC hc
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hw.and (eventually_ge_atTop 1))
  have ht₀ : 1 ≤ (T:ℝ) := by exact_mod_cast (hT T le_rfl).2
  let K' := max K (speed*T+C)
  have hK' : K ≤ K' := le_max_left _ _
  have hu₀ : 1 ≤ speed*T+C := le_add_of_nonneg_of_le (mul_nonneg speed_pos.le T.coe_nonneg) hC
  refine ⟨C,K',p,D,hC,hK.trans hK',hp,hH.trans hD,?_⟩
  intro t ht u hu z
  rcases le_total T t with he|he
  · exact ((hT t he).1 _ hu z).imp fun _ hg => hg.mono h hK hK' hp hu
  have he' : (t:ℝ) ≤ T*u^p := (NNReal.coe_le_coe.mpr he).trans
    (le_mul_of_one_le_right T.coe_nonneg (one_le_rpow hu (zero_le_one.trans hp)))
  have hg : Except (clocks t) (H*exp (-u)) (Cheap α t C u) := hc t ht u hu
  apply (hg.mono (mul_le_mul_of_nonneg_right hD (exp_pos _).le)).imp
  intro ω hw
  have hm := mul_le_of_le_one_left t.coe_nonneg hb.le
  constructor
  · intro x y hx hy
    refine ⟨hw _ _ hx (hy.trans hm),?_⟩
    exact (hw.crude h ht hC hu hp ht₀ he' hx (hy.trans hm)).trans
      (weaken h hu₀ (le_max_right _ _) hp le_rfl hu
        (le_add_of_nonneg_right (charge_nonneg _ _ _)) _)
  intro hz
  have hh := hw.crude h (x := 0) (y := z) ht hC hu hp ht₀ he'
    (by simpa using radius_nonneg α t) (by simpa using hz.trans hm)
  rw [sub_zero] at hh
  exact hh.trans (weaken h hu₀ (le_max_right _ _) hp le_rfl hu le_rfl _)

end
end KPZ.EnvelopeMarks
