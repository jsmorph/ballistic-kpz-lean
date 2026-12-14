module

public import KPZ.Realize.Reserve

@[expose] public section

namespace KPZ.Realize

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull

variable {F : Filter ℕ} {C : ℕ → Setup} {P : ℕ} {u v a b ξ p θ : ℝ}

def Interior (F : Filter ℕ) (C : ℕ → Setup) (P : ℕ) (u : ℝ) :=
  ∃ x ∈ attainable F C P, |u| < x.1

theorem advance_price (h : (u,a) ∈ attainable F C P)
    (k : (v,b) ∈ attainable F C P) (hu : 0 ≤ u) (hv : u < v) (hx : 0 < ξ) :
    ∀ᶠ θ in 𝓝[>] (0:ℝ), (u*(1+θ),a+ξ) ∈ attainable F C P := by
  let α (θ : ℝ) := u*θ/(v-u)
  have ha : Tendsto α (𝓝[>] 0) (𝓝 0) := by
    simpa [α] using ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi 0) (f := id) (a := (0:ℝ)) tendsto_id).const_mul u).div_const (v-u)
  have hb : Tendsto (fun θ => α θ*b+(1-α θ)*a) (𝓝[>] 0) (𝓝 a) := by
    simpa using (ha.mul_const b).add ((ha.const_sub 1).mul_const a)
  filter_upwards [self_mem_nhdsWithin,ha.eventually (eventually_lt_nhds zero_lt_one),
    hb.eventually (eventually_lt_nhds (lt_add_of_pos_right a hx))] with θ ht hα hβ
  have ht' : 0 < θ := ht
  have hv' : 0 < v-u := sub_pos.mpr hv
  have hn : 0 ≤ α θ := by unfold α; positivity
  have hz := Hull.convex F C P k h hn (sub_nonneg.mpr hα.le) (by ring)
  change (α θ*v+(1-α θ)*u,α θ*b+(1-α θ)*a) ∈ _ at hz
  have he : α θ*v+(1-α θ)*u = u*(1+θ) := by
    unfold α
    field_simp
    ring
  rw [he] at hz
  exact vertical hz hβ.le

theorem boost (h : (u,a) ∈ attainable F C P) (hi : Interior F C P u) (hx : 0 < ξ) :
    ∀ᶠ θ in 𝓝[>] (0:ℝ), (u*(1+θ),a+ξ) ∈ attainable F C P := by
  obtain ⟨⟨v,b⟩,hv,hv'⟩ := hi
  rcases le_total 0 u with hu|hu
  · exact advance_price h hv hu ((le_abs_self _).trans_lt hv') hx
  filter_upwards [advance_price (Hull.reflect h) hv (neg_nonneg.mpr hu)
    ((neg_le_abs _).trans_lt hv') hx] with θ hθ
  simpa only [neg_mul,neg_neg] using Hull.reflect hθ

structure SmallReserve (P : ℕ) (u ξ p θ : ℝ) : Prop where
  pos : 0 < θ
  le : θ ≤ 1
  width : 6*(1+|u|)*θ ≤ ξ/2
  fee : 5*chainBound P*θ ≤ p/2*(ξ/2)

theorem choose_reserve (h : (u,a) ∈ attainable F C P) (hi : Interior F C P u)
    (hx : 0 < ξ) (hp : 0 < p) :
    ∃ θ : ℝ, SmallReserve P u ξ p θ ∧ (u*(1+θ),a+ξ/4) ∈ attainable F C P := by
  have h₀ : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₁ : Tendsto (fun θ => 6*(1+|u|)*θ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using h₀.const_mul (6*(1+|u|))
  have h₂ : Tendsto (fun θ => 5*chainBound P*θ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using h₀.const_mul (5*chainBound P)
  have hs : ∀ᶠ θ in 𝓝[>] (0:ℝ), SmallReserve P u ξ p θ := by
    filter_upwards [self_mem_nhdsWithin,h₀.eventually (eventually_lt_nhds zero_lt_one),
      h₁.eventually (eventually_lt_nhds (show 0 < ξ/2 by positivity)),
      h₂.eventually (eventually_lt_nhds (show 0 < p/2*(ξ/2) by positivity))]
      with θ hθ hl hw hf
    exact ⟨hθ,hl.le,hw.le,hf.le⟩
  exact (hs.and (boost h hi (show 0 < ξ/4 by positivity))).exists

end
end KPZ.Realize
