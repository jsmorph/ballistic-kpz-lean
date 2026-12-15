module

public import KPZ.Range.Theorem
public import KPZ.Response.GradientVariation

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Comparison.Endpoint Response Equilibrium Real

variable {s : ℝ≥0} {ω : Slice} {R C p A q u : ℝ}

def Flat (s : ℝ≥0) (R : ℝ) (ω : Slice) : Prop :=
  ∀ i : ℤ, |(i:ℝ)| ≤ spatialWidth s →
    (∃ j : ℤ, |(j:ℝ)| ≤ R * spatialWidth s ∧
      IsOffer (initial 0) (evolved 0 ω) (reverse ω) 0 i j) ∧
    ∀ B : Box, (∀ z : ℤ, |(z:ℝ)| ≤ R * spatialWidth s → z ∈ B) →
      evolved 0 ω i = evolve 1 (initial 0) (ω B) i

theorem flat_of_bounded (hs : 0 < s) (hu : 1 ≤ u) (hC : 1 ≤ C) (hA : 0 < A) (hq : 0 < q)
    (hω : Regular ω) (h : Range.Bounded s C p u (reverse ω))
    (hg : BoundedBox false s 1 (A*u^q*beta s) (reverse ω)) :
    Flat s (C*(1+A+C)*u^(max p q)) ω := by
  intro i hi
  have h₀ (j : ℤ) : initial 0 j = 0 := by simp [initial,walk]
  obtain ⟨j,k,hk,he⟩ := evolution_offer hω 0 i
  have hf := he
  rw [h₀,zero_add,sub_zero] at hf
  simp only [BoundedBox,one_mul] at hg
  obtain ⟨ht,ht'⟩ := hg i i hi hi
  obtain ⟨l,hl⟩ := ht.exists
  rw [cost_eq hl] at ht'
  have hv := evolution_offers hω 0 i i l hl
  rw [h₀,zero_add,sub_zero,hf] at hv
  have hm : (speed*s-k)/beta s ≤ A*u^q :=
    (div_le_iff₀ (beta_pos _)).mpr (by linarith only [abs_le.mp ht',hv])
  have hb : C*(1 + (speed*s-k)/beta s + C*u^p)*spatialWidth s ≤
      C*(1+A+C)*u^(max p q)*spatialWidth s := by
    rw [mul_assoc C (1+A+C)]
    have hc := zero_lt_one.trans_le hC
    apply mul_le_mul_of_nonneg_right _ (spatialWidth_pos hs).le
    apply mul_le_mul_of_nonneg_left _ hc.le
    linarith only [hm,one_le_rpow hu (hq.le.trans (le_max_right p q)),
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hu (le_max_right p q)) hA.le,
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hu (le_max_left p q)) hc.le]
  constructor
  · obtain ⟨B,w,hw,hew,hsw⟩ := score_has_path hk
    have hd := (h i hi B w hw).2 w [] (List.append_nil _).symm
    rw [hew,hsw] at hd
    exact ⟨j,hd.trans hb,k,hk,he⟩
  intro B hB
  have hr := (h.safe hω.1 hω.2 i j hi (hk ▸ WithBot.coe_ne_bot)).2 B
  rw [Q0,score0_eq hk] at hr
  obtain ⟨m,⟨w,hw,_,hsw⟩,hm⟩ := hr fun z hz => hB z (hz.trans hb)
  apply le_antisymm
  · have hx := hw.le_height 1 (initial 0)
    simp only [reverse,List.reverse_reverse,nsmul_one,h₀,zero_add] at hx
    rw [hf]
    linarith only [hm,hx,show (m:ℝ) ≤ score w from Nat.cast_le.mpr hsw]
  obtain ⟨w,hw,hsw⟩ := height_attained 1 (initial 0) (reverse ω B) i
  simp only [reverse,List.reverse_reverse,nsmul_one] at hsw
  rw [hsw]
  exact path_le_evolution _ hω hw


theorem flat :
    ∃ C p δ : ℝ, 1 ≤ C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ s : ℝ≥0 in atTop,
      ∀ u : ℝ, 1 ≤ u → u ≤ (s:ℝ)^δ →
        Except (clocks s) (C * exp (-u)) (Flat s (C*u^p)) := by
  obtain ⟨C,p,hC,hp,h⟩ := Range.bounded
  obtain ⟨A,q,δ,hA,hq,hδ,hg⟩ := Range.estimates.compact (D := 1) le_rfl (q := 0) le_rfl
  have hc : C + A ≤ C*(1+A+C) := by nlinarith
  refine ⟨C*(1+A+C),max p q,δ,by linarith,(zero_lt_one.trans_le hp).trans_le (le_max_left _ _),hδ,?_⟩
  filter_upwards [eventually_ge_atTop 1,hg] with s hs hg u hu hu'
  have hl := hg u hu hu' false
  rw [Real.rpow_zero,mul_one] at hl
  have ha := ((h s hs u hu).and hl).pull (reverse_clocks s)
  apply (ha.mono ?_).eventually
  · filter_upwards [regular_ae s] with ω hω he
    exact flat_of_bounded (zero_lt_one.trans_le hs) hu hC hA hq hω he.1 he.2
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hc (exp_pos _).le

end
end KPZ.Mixing
