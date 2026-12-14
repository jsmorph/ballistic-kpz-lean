module

public import KPZ.Realize.Geometry

@[expose] public section

namespace KPZ.Realize

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull

variable {P J r t m T : ℕ} {u θ ξ p a : ℝ} {c : Setup}
  {F : Filter ℕ} {C : ℕ → Setup} {ω : Inputs} {j : ℤ}

def Reaches (c : Setup) (P T : ℕ) (u a ξ : ℝ) (j : ℤ) (ω : Inputs) : Prop :=
  Travel c P ω 0 (finish T j) ((a+ξ)*T) (strip c u 0 (ξ*T))

namespace Allocation

variable {f : Strategy c P t r} (h : Allocation P J r t m T u θ) (hs : SmallReserve P u ξ p θ)
  (hg : Good f (u*(1+θ),a+ξ/4) (θ/32) m ω)

include h hs hg in
theorem slow (hj : |(j:ℝ)-u*T| ≤ θ/32*T) :
    2*|j-(f.runs m).j ω| ≤ (T:ℤ)-↑(t*m) := by
  have he := h.endpoint hs hg
  rw [abs_sub_comm] at he
  have h₁ : 2*|(j:ℝ)-(f.runs m).j ω| ≤ ((T-t*m:ℕ):ℝ) := by
    linarith only [he,hj,h.lower,abs_sub_le (j:ℝ) (u*T) ((f.runs m).j ω),
      mul_nonneg hs.pos.le (Nat.cast_nonneg T)]
  rw [Nat.cast_sub h.main] at h₁
  exact_mod_cast h₁

include h hs hg in
theorem completes (hspace : Spacing J P) (ha : 0 ≤ a) (hx : 0 < ξ)
    (hj : |(j:ℝ)-u*T| ≤ θ/32*T) (hf : funds c P (finish T j) (2*(T-t*m)) ω ≤ ξ/2*T) :
    Reaches c P T u a ξ j ω := by
  have h₁ := run_in (ω := ω) (S := strip c u 0 (ξ*T)) (m := m) f (by
    intro i hi v hv
    apply h.in_strip hs hg hi _ (show v ∈ c.around _ (r+31009+1) from Setup.square_tile hv)
    push_cast
    linarith only [h.pad,Nat.cast_nonneg (α := ℝ) P,Nat.cast_nonneg (α := ℝ) r])
  have h₂ := final_leg c (x := finish (t*m) ((f.runs m).j ω)) (y := finish T j) (D := T-t*m)
    hspace (by have := h.ready; have := h.main; unfold finish; simp only; omega)
    (by unfold finish; simp only; omega) (h.slow hs hg hj) ω
  have hd : ((T-t*m+3*P:ℕ):ℝ) ≤ 3*θ*T := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h.upper,h.pad,Nat.cast_nonneg (α := ℝ) r]
  apply (h₁.append (h₂.mono hf (h.in_strip hs hg le_rfl hd))).mono _ (Set.Subset.refl _)
  have hθ : θ/32 ≤ ξ/4 := by
    linarith only [hs.width,hs.pos,mul_nonneg (abs_nonneg u) hs.pos.le]
  have hq := hg.price
  simp only at hq
  have hm := mul_le_mul_of_nonneg_left h.length (show 0 ≤ a+ξ/2 by positivity)
  linarith only [hq,hm,mul_le_mul_of_nonneg_right hθ (show 0 ≤ (t:ℝ)*m by positivity)]

end Allocation

theorem realize_joint [F.NeBot] (hs : Spacing J P) (h : (u,a) ∈ attainable F C P)
    (hi : Interior F C P u) (hx : 0 < ξ) (hp : 0 < p) :
    ∃ δ > (0:ℝ), ∀ᶠ y in (atTop : Filter ℕ) ×ˢ F, ∀ j : ℤ, |(j:ℝ)-u*y.1| ≤ δ*y.1 →
      (inputs (C y.2).Λ).real {ω | ¬ Reaches (C y.2) P y.1 u a ξ j ω} ≤ p := by
  obtain ⟨θ,hθ,hb⟩ := choose_reserve h hi hx hp
  have hd : 0 < θ/32 := div_pos hθ.pos (by norm_num)
  obtain ⟨t,r,ht,hg⟩ := cycles hb hd (half_pos hp)
  refine ⟨θ/32,hd,?_⟩
  filter_upwards [tendsto_fst.eventually (allocation P J r u ht hθ.pos hθ.le),
    ((cycles_tendsto ht hθ.pos).prodMap tendsto_id).eventually hg] with y hT hn
  obtain ⟨T,n⟩ := y
  obtain ⟨f,hf⟩ := hn
  intro j hj
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hf
      (hT.prob hθ (C n) j hx)).trans (by linarith)))
  intro ω hω
  by_contra he
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,not_le] at he
  exact hω (hT.completes hθ he.1 hs (Hull.nonneg h) hx hj he.2.le)

theorem realize [F.NeBot] (hs : Spacing J P) (h : (u,a) ∈ attainable F C P)
    (hi : Interior F C P u) (hx : 0 < ξ) (hp : 0 < p) :
    ∃ δ > (0:ℝ), ∀ᶠ T : ℕ in atTop, ∀ᶠ n in F, ∀ j : ℤ, |(j:ℝ)-u*T| ≤ δ*T →
      (inputs (C n).Λ).real {ω | ¬ Reaches (C n) P T u a ξ j ω} ≤ p := by
  obtain ⟨δ,hd,he⟩ := realize_joint hs h hi hx hp
  exact ⟨δ,hd,he.curry⟩

theorem realize_floor [F.NeBot] (hs : Spacing J P) (h : (u,a) ∈ attainable F C P)
    (hi : Interior F C P u) (hx : 0 < ξ) (hp : 0 < p) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n in F,
      (inputs (C n).Λ).real {ω | ¬ Reaches (C n) P T u a ξ ⌊u*T⌋ ω} ≤ p := by
  obtain ⟨δ,hd,he⟩ := realize hs h hi hx hp
  filter_upwards [he,eventual_small 1 hd] with T hT ht
  filter_upwards [hT] with n hn
  apply hn
  rw [abs_le]
  constructor <;> linarith only [ht,Int.floor_le (u*T),Int.lt_floor_add_one (u*T)]

end
end KPZ.Realize
