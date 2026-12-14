module

public import KPZ.Realize.Box

@[expose] public section

namespace KPZ.Realize

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull

variable {F : Filter ℕ} {C : ℕ → Setup} {J P R T : ℕ} {c : Setup}
  {u v a b p : ℝ} {j : ℤ} {ω : Inputs}

theorem symmetric_price (h : (v,a) ∈ attainable F C P) (hv : 0 < v) (hu : |u| ≤ v) :
    (u,a) ∈ attainable F C P := by
  rw [abs_le] at hu
  have ht : 0 < 2*v := by positivity
  have hx := Hull.convex F C P h (Hull.reflect h)
    (show 0 ≤ (u+v)/(2*v) from div_nonneg (by linarith) ht.le)
    (show 0 ≤ (v-u)/(2*v) from div_nonneg (by linarith) ht.le) (by field_simp; ring)
  change ((u+v)/(2*v)*v+(v-u)/(2*v)*(-v),(u+v)/(2*v)*a+(v-u)/(2*v)*a) ∈ _ at hx
  convert hx using 1
  ext <;> dsimp <;> field_simp <;> ring

theorem Reaches.square (h : Reaches c P T u a 1 j ω)
    (ht : 15503 ≤ T) (hr : 2+2*|u|+1 ≤ (R:ℝ)) :
    Travel c P ω 0 (finish T j) ((a+1)*T) (c.square 0 ((R+2)*T)) := by
  obtain ⟨q,w,hf,hq,hv⟩ := h
  exact ⟨q,w,hf,hq,fun v hw => strip_box ht hr zero_lt_one (hv v hw) (row_bound hf hw)⟩

theorem compact_velocity [F.NeBot] (hs : Spacing J P) (hb : 0 ≤ b) (hi : Interior F C P b) :
    ∃ D : ℕ, ∃ A > (0:ℝ), ∀ p > (0:ℝ), ∀ᶠ y in (atTop : Filter ℕ) ×ˢ F,
      ∀ j : ℤ, |(j:ℝ)| ≤ b*y.1 → (inputs (C y.2).Λ).real
        {ω | ¬ Travel (C y.2) P ω 0 (finish y.1 j) (A*y.1)
          ((C y.2).square 0 (D*y.1))} ≤ p := by
  obtain ⟨⟨v,a⟩,hv,hv'⟩ := hi
  change |b| < v at hv'
  rw [abs_of_nonneg hb] at hv'
  have ha : 0 ≤ a := Hull.nonneg hv
  obtain ⟨R,hR⟩ := exists_nat_gt (2+2*b+1)
  refine ⟨R+2,a+1,by positivity,?_⟩
  intro p hp
  let Q (s : Set ℝ) := ∀ᶠ y in (atTop : Filter ℕ) ×ˢ F, ∀ j : ℤ,
    (j:ℝ)/y.1 ∈ s → (inputs (C y.2).Λ).real
      {ω | ¬ Travel (C y.2) P ω 0 (finish y.1 j) ((a+1)*y.1)
        ((C y.2).square 0 ((R+2)*y.1))} ≤ p
  have h : Q (Set.Icc (-b) b) := by
    apply isCompact_Icc.induction_on (p := Q)
    · exact Eventually.of_forall (fun _ _ h => False.elim h)
    · intro s t hst ht
      exact ht.mono (fun _ hh j hj => hh j (hst hj))
    · intro s t h₁ h₂
      exact (h₁.and h₂).mono (fun _ hh j hj => hj.elim (hh.1 j) (hh.2 j))
    intro u hu
    have hu' : |u| ≤ b := abs_le.mpr hu
    have h₁ := symmetric_price hv (hb.trans_lt hv') (hu'.trans hv'.le)
    have h₂ : Interior F C P u := ⟨_,hv,hu'.trans_lt hv'⟩
    obtain ⟨δ,hd,he⟩ := realize_joint hs h₁ h₂ zero_lt_one hp
    refine ⟨Metric.ball u δ,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hd),?_⟩
    unfold Q
    filter_upwards [he,tendsto_fst.eventually (eventually_ge_atTop 15503)] with y hy hT
    intro j hj
    have hT' : (0:ℝ) < y.1 := by exact_mod_cast (show 0 < y.1 by omega)
    rw [Metric.mem_ball,Real.dist_eq,div_sub' hT'.ne',mul_comm _ u,abs_div,abs_of_pos hT',
      div_lt_iff₀ hT'] at hj
    apply (measureReal_mono _ (measure_ne_top _ _)).trans (hy j hj.le)
    exact fun ω hω hr => hω (hr.square hT (by linarith only [hu',hR]))
  unfold Q at h
  filter_upwards [h,tendsto_fst.eventually (eventually_gt_atTop 0)] with y hy ht
  intro j hj
  have ht' : (0:ℝ) < y.1 := by exact_mod_cast ht
  apply hy j
  apply abs_le.mp
  rwa [abs_div,abs_of_pos ht',div_le_iff₀ ht']

end
end KPZ.Realize
