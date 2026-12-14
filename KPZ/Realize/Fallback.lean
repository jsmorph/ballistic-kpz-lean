module

public import KPZ.Realize.Uniform

@[expose] public section

namespace KPZ.Realize

open MeasureTheory Filter Penalty Road Local Junction Tests
open scoped Classical
noncomputable section

variable {c : Setup} {P T J : ℕ} {j : ℤ} {u ν ξ : ℝ} {S : Set Vertex} {ω : Inputs}

def optimal (c : Setup) (P T : ℕ) (j : ℤ) (S : Set Vertex) (ω : Inputs) (i : ℕ) :=
  ∀ q : ℚ, Travel c P ω 0 (finish T j) q S → accepts c P T j q S (paths i) ω

theorem optimal_exists (c : Setup) (P T : ℕ) (j : ℤ) (S : Set Vertex) (ω : Inputs) :
    ∃ i, optimal c P T j S ω i := by
  let O := c.offers S (c.junction P 0 ω) (c.junction P (finish T j) ω) ω
  have h (q : ℚ) (hq : Travel c P ω 0 (finish T j) q S) : ∃ x ∈ O, -x ≤ q := by
    obtain ⟨x,p,hp,hx,hv⟩ := hq
    exact ⟨-x,⟨p,by rwa [neg_neg],hv⟩,by rwa [neg_neg]⟩
  by_cases hn : O.Nonempty
  · have hf : O.Finite := c.offers_finite _ _ _ _
    obtain ⟨p,hp,hv⟩ := hn.csSup_mem hf
    obtain ⟨i,rfl⟩ := paths_onto p
    refine ⟨i,fun q hq => accepts_iff.mpr ⟨_,hp,?_,hv⟩⟩
    obtain ⟨x,hx,he⟩ := h q hq
    exact (neg_le_neg (le_csSup hf.bddAbove hx)).trans he
  refine ⟨0,fun q hq => ?_⟩
  obtain ⟨x,hx,_⟩ := h q hq
  exact absurd ⟨x,hx⟩ hn

def cheapest (c : Setup) (P T : ℕ) (j : ℤ) (S : Set Vertex) (ω : Inputs) :=
  Nat.find (optimal_exists c P T j S ω)

theorem cheapest_measurable (c : Setup) (P T : ℕ) (j : ℤ) (S : Set Vertex) :
    Measurable (cheapest c P T j S) :=
  measurable_find (optimal_exists _ _ _ _ _) fun i => measurableSet_setOfPred.mpr
    (Measurable.forall fun q : ℚ => (measurable_travel c P T j q S).imp
      (measurable_accepts _ _ _ _ _ _ (paths i)))

theorem cheapest_uses (c : Setup) (P T : ℕ) (j : ℤ) (S : Set Vertex) :
    Uses (domain c P T j S) (cheapest c P T j S) := by
  intro ω η he
  have h : optimal c P T j S ω = optimal c P T j S η := by
    funext i
    unfold optimal
    apply propext
    exact forall_congr' fun q => imp_congr (Iff.of_eq (travel_uses c P T j q S ω η he))
      (Iff.of_eq (accepts_uses c P T j q S (paths i) ω η he))
  apply le_antisymm
  · apply Nat.find_min'
    rw [h]
    exact Nat.find_spec (optimal_exists _ _ _ _ _ _)
  apply Nat.find_min'
  rw [← h]
  exact Nat.find_spec (optimal_exists _ _ _ _ _ _)

theorem cheapest_spec (h : Travel c P ω 0 (finish T j) u S) :
    accepts c P T j u S (paths (cheapest c P T j S ω)) ω := by
  have hv (q : ℚ) (hq : u < q) :
      accepts c P T j q S (paths (cheapest c P T j S ω)) ω := by
    obtain ⟨x,p,hp,hx,he⟩ := h
    exact Nat.find_spec (optimal_exists c P T j S ω) q ⟨x,p,hp,hx.trans hq.le,he⟩
  obtain ⟨q,hq,_⟩ := exists_rat_btwn (show u < u+1 by linarith)
  refine ⟨(hv q hq).1,?_⟩
  by_contra! h'
  obtain ⟨w,hw,hw'⟩ := exists_rat_btwn h'
  exact hw'.not_ge (hv w hw).2

theorem fallback (hs : Spacing J P) (hν : ν ≤ 1) (hv : 100002 ≤ (1-ν)*J)
    (hu : |u| < ν) (hξ : 0 < ξ) :
    ∃ δ > (0:ℝ), ∀ᶠ T : ℕ in atTop, ∀ j : ℤ, |(j:ℝ)-u*T| ≤ δ*T →
      ∀ c : Setup, ∃ w, Plan J 0 (finish T j) w ∧ ∀ ω,
        accepts c P T j (c.chargeList P w ω) (strip c u 0 (ξ*T))
          (paths (cheapest c P T j (strip c u 0 (ξ*T)) ω)) ω := by
  let δ := min (ν-|u|) (ξ/4)
  have hd : 0 < δ := lt_min (sub_pos.mpr hu) (by positivity)
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop 15503,
    Hull.eventual_small (6*P+1) (show 0 < ξ/2 by positivity)] with T ht hT he
  intro j hj c
  have ht' : (J:ℤ) ≤ (finish T j).1 - (0:Point).1 := by simpa [finish]
  have h₁ : |(j:ℝ)| ≤ ν*T := by
    have hx := abs_sub_abs_le_abs_sub (j:ℝ) (u*T)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T)] at hx
    linarith only [hx,hj,mul_le_mul_of_nonneg_right
      (show δ ≤ ν-|u| from min_le_left _ _) (Nat.cast_nonneg T)]
  obtain ⟨v,b,w,_,hb,hv',hw,_,hh⟩ := c.connect hs hν hv ht' (by simpa [finish] using h₁)
  simp only [finish,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,Int.cast_natCast,mul_zero,
    zero_add] at hb hv'
  subst b
  have hdv : |v-u| ≤ δ := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast (show 0 < T by omega) : (0:ℝ) < T)
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T),← abs_mul,sub_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T)]
    simpa only [hv',add_zero] using hj
  refine ⟨w,hw,fun ω => cheapest_spec ?_⟩
  obtain ⟨q,p,hp,hq,hl⟩ := hh ω
  refine ⟨q,p,hp,(le_abs_self _).trans hq,?_⟩
  intro a ha
  have hl' := hl a ha
  have hr := row_bound hp ha
  have hr' : |(c.row a:ℝ)| ≤ 2*T := by
    exact_mod_cast (show |c.row a| ≤ 2*(T:ℤ) by rw [abs_le]; omega)
  have hd' : |(v-u)*c.row a| ≤ ξ/4*(2*T) := by
    rw [abs_mul]
    exact mul_le_mul (hdv.trans (min_le_right _ _)) hr' (abs_nonneg _) (by positivity)
  simp only [strip,Setup.corridor,Set.mem_ofPred_eq,add_zero] at hl' ⊢
  have hx := abs_sub_le (c.column a:ℝ) (v*c.row a) (u*c.row a)
  rw [← sub_mul] at hx
  linarith only [hl',he,hx,hd']

end
end KPZ.Realize
