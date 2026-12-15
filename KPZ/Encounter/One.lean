module

public import KPZ.Encounter.Radii
public import KPZ.Encounter.Within

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Geometry
open Response.Coordinates.Shell
open Matching.Bounds
variable {D M : ℕ} {g : Grid D M} {n N : ℝ≥0} {S : Set ℝ} {e f : Experiment}
    {ρ G ξ ξ' w₀ L : ℝ} {μ : Modulus} {p : Parameters} {q : Sample}

def meets (g : Grid D M) (S : Set ℝ) (N : ℝ≥0) (D₀ ξ ξ' w₀ : ℝ) (e : Experiment)
    (i : Fin M) : Set Sample :=
  {q | ∀ ⦃J⦄, J = e.A ∨ J = e.B →
    Meeting (Band.cuts S) q.2 q.1 N (2^g.level i) D₀ ξ ξ' w₀ J}

structure One (p : Parameters) (e : Experiment) (n N : ℝ≥0) (g : Grid D M)
    (S : Set ℝ) (ρ L D₀ ξ ξ' w₀ : ℝ) where
  enc : Shell.Encounter p e n N M
  bulk : ∀ ⦃q⦄, q ∈ enc.good → Bulk e n N ρ (ratio p.depth) L q
  meeting : ∀ i, enc.meet i ⊆ meets g S N D₀ ξ ξ' w₀ e i

theorem one {D₀ H H' d d' : ℝ} {U V : Set Sample}
    (hn : 1 ≤ (n:ℝ))
    (hH : 1 ≤ p.H) (hu : H+H' ≤ p.H) (h₀ : 0 < H) (h₁ : 0 < H')
    (hd : p.d ≤ d) (hd' : p.d ≤ d') (hm : (mass e N).real Set.univ ≤ (n:ℝ)^p.d)
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hm₁ : (mass e N).real Uᶜ ≤ H*(n:ℝ)^(-2*d)) (hm₂ : (mass e N).real Vᶜ ≤ H'*(n:ℝ)^(-2*d'))
    (hb : ∀ q ∈ U, Bulk e n N ρ (ratio p.depth) L q)
    (hv : ∀ q ∈ V, ∀ τ, Bulk e n N ρ τ L q → q ∈ Frequent 40 (meets g S N D₀ ξ ξ' w₀ e)) :
    Nonempty (One p e n N g S ρ L D₀ ξ ξ' w₀) := by
  refine ⟨⟨⟨U ∩ V,meets g S N D₀ ξ ξ' w₀ e,hU.inter hV,
    hm.trans (le_mul_of_one_le_left (by positivity) hH),?_,
    fun q hq => hv q hq.2 _ (hb q hq.1)⟩,fun q hq => hb q hq.1,fun _ => Set.Subset.rfl⟩⟩
  rw [Set.compl_inter]
  apply (measureReal_union_le _ _).trans
  apply (add_le_add hm₁ hm₂).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (by positivity))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hn (by linarith only [hd])) h₀.le)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn
      (by linarith only [hd'])) h₁.le)

private def relax {J : Prizes} {c : Center} {y : Input} {z : ℤ} {r : ℝ}
    (h : Witness J N c y L z) (hr : L ≤ r) : Witness J N c y r z :=
  ⟨h.index,h.front,h.back,h.first,h.last,h.finish,h.near.1,h.near.2.1,
    h.near.2.2.trans (add_le_add le_rfl hr)⟩

theorem Schedule.large {D₀ : ℝ} {d l₀ : ℕ}
    (h : Schedule n N ρ G D₀ w₀ d l₀ g) (hn : 1 ≤ (n:ℝ)) (hN : n ≤ N) (hρ : 0 < ρ) (i : Fin M) :
    32*(dyad (g.level i):ℝ) ≤ N := by
  have ht := rpow_le_rpow_of_exponent_le hn (show 1-ρ/8 ≤ 1 by linarith)
  rw [rpow_one] at ht
  exact (h.room i).trans (ht.trans (NNReal.coe_le_coe.mpr hN))

namespace One

variable (a : One p e n N g S ρ L (Matching.Bounds.D μ) ξ ξ' w₀)
    {l₀ : ℕ} (h : Schedule n N ρ G (Matching.Bounds.D μ) w₀ p.depth l₀ g)

include h

theorem room (hn : 1 ≤ (n:ℝ)) (hN : n ≤ N) (hρ : 0 < ρ) (i : Fin M)
    (hq : q ∈ a.enc.good) :
    8*(dyad (g.level i):ℝ) ≤ q.1.2 ∧ 8*(dyad (g.level i):ℝ) ≤ (N:ℝ)-q.1.2 := by
  have ht := a.bulk hq
  have hp := NNReal.coe_pos.mpr (dyad_pos (g.level i))
  constructor
  · linarith only [ht.start,h.room i,hp]
  · linarith only [ht.stop,h.large hn hN hρ i,hp]

theorem confined {A : Small μ ξ ξ' w₀} (hn : 1 ≤ (n:ℝ)) (hN : n ≤ N) (hρ : 0 < ρ)
    {i : Fin M} (hl : Level A S (g.window i) p.depth (g.level i))
    (hs : 5*L ≤ ratio p.depth * beta (2^g.level i)) (hq : q ∈ a.enc.good)
    (hr : AtRadius μ (Band.cuts S) q.2 N (2^g.level i) (K μ) (ratio p.depth))
    (hy : Annulus.Sampled (horizons (Band.cuts S) q.1 N) q.2)
    (hc : WellCut N (g.window i) q) : Within e N L (g.window i) q := by
  obtain ⟨hu,hv⟩ := a.room h hn hN hρ i hq
  exact within hl (a.bulk hq) hs hr hy hc hu hv (h.low i)

theorem original (hn : 1 ≤ (n:ℝ)) (hN : n ≤ N) (hρ : 0 < ρ)
    (hrat : ∀ z : ℚ, (z:ℝ) ∈ S) {i : Fin M}
    (hs : 5*L ≤ ratio p.depth * beta (2^g.level i)) (hq : q ∈ a.enc.good)
    (hr : AtRadius μ (Band.cuts S) q.2 N (2^g.level i) (K μ) (ratio p.depth))
    (hy : Annulus.Sampled (horizons (Band.cuts S) q.1 N) q.2)
    (hm : q ∈ a.enc.meet i) :
    Original (Band.cuts S) q.2 q.1 N (2^g.level i) (ratio p.depth) μ
      (Matching.Bounds.D μ) ξ ξ' w₀ e := by
  obtain ⟨hu,hv⟩ := a.room h hn hN hρ i hq
  have hz : 0 ∈ Band.cuts S := Band.subset_cuts S (by simpa using hrat 0)
  obtain ⟨⟨U,V,hh⟩,hb⟩ := (a.bulk hq).geometry hy (horizons_start _ _ _)
    (horizons_subset _ _ _ hz) (horizons_stop _ _ _)
  have hL : L ≤ ratio p.depth * beta (2^g.level i) :=
    by linarith only [hs,mul_pos (ratio_pos p.depth) (beta_pos (2^g.level i))]
  refine ⟨hy,scaled_cut hrat _,hu,hv,⟨relax U hL,relax V hL,hh⟩,?_,
    fun _ hj => hr.from_maximal hu hv hy (hb hj).1,a.meeting i hm⟩
  intro J hj
  have hJ := (hb hj).1
  exact ⟨hJ.upper,hJ.attained,fun _ _ _ _ _ hi hw hk hq' =>
    (hJ.option hi hw hk hq').trans (add_le_add le_rfl hL)⟩

end One

end
end KPZ.Encounter
