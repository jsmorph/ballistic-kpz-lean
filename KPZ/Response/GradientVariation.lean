module

public import KPZ.Response.StartingSites
public import KPZ.Fields.Routes

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration Equilibrium Fields

def gradientGap (i : ℤ) (p : Heights × Slice) :=
  (evolved p.1 p.2 (i+1) - evolved p.1 p.2 i) -
    (evolved 0 p.2 (i+1) - evolved 0 p.2 i)

def gradientTotal (ℓ : ℕ) (p : Heights × Slice) :=
  variation (evolved p.1 p.2) (evolved 0 p.2) ℓ

def EndpointControl (n : ℕ) (c u A : ℝ) (i j : ℤ) (p : Heights × Slice) : Prop :=
  WalkCosts n c u (translate i p.1) ∧ GoodSite n c u i (reverse p.2) ∧
    Affordable n i j A (reverse p.2)

variable {n ℓ r : ℕ} {c u A : ℝ} {x : Heights} {ω : Slice}

theorem gradientTotal_eq (ℓ : ℕ) (p : Heights × Slice) :
    gradientTotal ℓ p = ∑ i ∈ Finset.range ℓ, |gradientGap i p| := rfl

@[fun_prop] theorem measurable_evolved (i : ℤ) :
    Measurable (fun p : Heights × Slice => evolved p.1 p.2 i) :=
  (measurable_pi_apply i).comp (measurable_evolution.comp
    ((Measurable.of_eval fun j => (measurable_walk j).comp measurable_fst).prodMk measurable_snd))

@[fun_prop] theorem measurable_gradientGap (i : ℤ) : Measurable (gradientGap i) := by
  have h (j) := (measurable_evolved j).comp (show
    Measurable (fun p : Heights × Slice => ((0 : Heights),p.2)) by fun_prop)
  exact ((measurable_evolved _).sub (measurable_evolved _)).sub ((h _).sub (h _))

@[fun_prop] theorem measurable_gradientTotal (ℓ : ℕ) : Measurable (gradientTotal ℓ) := by
  simp_rw [show gradientTotal ℓ = fun p => ∑ i ∈ Finset.range ℓ, |gradientGap i p|
    from funext (gradientTotal_eq _)]
  fun_prop

private theorem controlled_start (hω : Regular ω) (hn : 0 < n) (hc : 0 < c)
    (hr : 4/c*u*spatialWidth n ≤ r) {i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ ℓ)
    (hg : GoodSite n c u i (reverse ω)) (hx : WalkCosts n c u (translate i x)) :
    InEnvelope (initial x) (evolved x ω) (reverse ω) 0 (-r) (ℓ+r) i := by
  obtain ⟨j,hj⟩ := evolution_offer hω x i
  have he := (hg.start_bound hω hx hn hc hj).trans hr
  rw [← Int.cast_sub,← cast_abs_int,Nat.cast_le] at he
  exact ⟨j,by omega,by omega,hj⟩

theorem gradientTotal_control (hω : Regular ω) (hn : 0 < n) (hc : 0 < c) (hu : 0 < u)
    (hr : 4/c*u*spatialWidth n ≤ r)
    (h₀ : EndpointControl n c u A 0 (ℓ+r) (x,ω))
    (hℓ : EndpointControl n c u A ℓ (-r) (x,ω)) :
    gradientTotal ℓ (x,ω) ≤ 2*(A + u*beta n) := by
  have hs (y : Heights) (hy : WalkCosts n c u (translate 0 y))
      (hy' : WalkCosts n c u (translate ℓ y)) (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ ℓ) :
      InEnvelope (initial y) (evolved y ω) (reverse ω) 0 (-r) (ℓ+r) i :=
    inEnvelope_between hω.1 hω.2 (evolution_offers hω y) hi hi'
      (controlled_start hω hn hc hr le_rfl (by omega) h₀.2.1 hy)
      (controlled_start hω hn hc hr (by omega) le_rfl hℓ.2.1 hy') (evolution_offer hω _ _)
  obtain ⟨k,hk,hk'⟩ := h₀.2.2
  obtain ⟨l,hl,hl'⟩ := hℓ.2.2
  apply (variation_le hω.1 hω.2 (evolution_offers hω x) (evolution_offers hω 0)
    (hk ▸ WithBot.coe_ne_bot) (hl ▸ WithBot.coe_ne_bot)
    (hs x h₀.1 hℓ.1) (hs 0 (walkCosts_zero hn hc hu _) (walkCosts_zero hn hc hu _))).trans
  rw [score0_eq hk,score0_eq hl]
  rw [NNReal.coe_natCast] at hk' hl'
  linarith only [hk',hl',h₀.2.1.score_bound hn hc hu (-r),hℓ.2.1.score_bound hn hc hu (ℓ+r)]

end Response

end
end KPZ
