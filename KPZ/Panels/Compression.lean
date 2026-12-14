module

public import KPZ.Panels.High
public import KPZ.Panels.Tour
public import KPZ.Savings.Theorem

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction KPZ.Lattice

variable {J P N V d : ℕ} {C D F δ A G : ℝ} {c : Setup} {ω : Inputs} {X : ℤ → ℤ}

theorem radius_pos (P : ℕ) : 0 < radius P := by unfold radius margin; omega

theorem tourFactor_large (hd : N ≤ V) (d : ℕ) : N ≤ tourFactor d * V :=
  hd.trans (Nat.le_mul_of_pos_left _ (tourFactor_pos d))

theorem high_swept (hA : 0 ≤ A) (hb : (atRow c X 0).natAbs ≤ N) (hn : 0 < N)
    (d P : ℕ) (ω : Inputs) :
    highSavings c P A ω (cells c X N d) ≤
    Savings.swept (Savings.coords false 0) (2*d+1) 0 N (17*variation c X N)
      0 (tourFactor d*variation c X N) 1 (fun y => high A (c.saving P (radius P) y ω)) := by
  rw [trace_sum]
  exact Savings.le_swept (trace_valid (path_tour hb hn d))
    (by rw [trace_eq]; exact path_cover hb d) (fun _ => high_nonneg hA _)

theorem compression_arithmetic (hd : 0 ≤ D) (hF : 1 ≤ F) (hA : 0 < A)
    (h₁ : 17*C ≤ δ/2*F) (h₂ : D*(tourFactor d+1) ≤ δ/2*A)
    (hn : 0 < N) (hv : N ≤ V) :
    C*(F*N+17*V/F) + D*(1+((↑(tourFactor d*V):ℝ)+1)/A) ≤ (C*F+D)*N + δ*V := by
  have h₃ : C*(17*V/F) ≤ δ/2*V := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < F)]
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) V)]
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hv' : (1:ℝ) ≤ V := by exact_mod_cast hn.trans_le hv
  have h₄ : D*(((↑(tourFactor d*V):ℝ)+1)/A) ≤ δ/2*V := by
    rw [← mul_div_assoc,div_le_iff₀ hA,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) V),
      mul_le_mul_of_nonneg_left hv' hd]
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left hn' hd]

def sweepBound (c : Setup) (P d : ℕ) (A C D F : ℝ) (L : ℕ) (ω : Inputs) :=
  ∀ N V : ℕ, Savings.swept (Savings.coords false 0) (2*d+1) 0 N (17*V)
    0 L 1 (fun y => high A (c.saving P (radius P) y ω)) ≤
      C*(F*N+17*V/F) + D*(1+(L+1)/A)

theorem sweepBound_measurable (c : Setup) (P d : ℕ) (A C D F : ℝ) (L : ℕ) :
    MeasurableSet {ω | sweepBound c P d A C D F L ω} := by
  apply measurableSet_setOfPred.mpr
  refine Measurable.forall fun N => Measurable.forall fun V => ?_
  exact measurableSet_setOfPred.mp (measurableSet_le
    (Savings.measurable_swept (Z := fun y => high A ∘ c.saving P (radius P) y)
      (fun _ => (high_measurable _).comp (c.saving_measurable _ _ _))) measurable_const)

theorem compression_bound (hs : Spacing J P) (d : ℕ) (hδ : 0 < δ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ᶠ A : ℝ in atTop, ∀ c : Setup,
      OnEvents (inputs c.Λ) (fun N ω => ∀ X, (atRow c X 0).natAbs ≤ N →
        highSavings c P A ω (cells c X N d) ≤ G*N + δ*variation c X N) := by
  obtain ⟨C,hC,h⟩ := Savings.compression hs (radius_pos P) 1
  let F := max 1 (17*C/(δ/2))
  have hF : 1 ≤ F := le_max_left _ _
  have h₁ : 17*C ≤ δ/2*F := by
    rw [mul_comm (δ/2),← div_le_iff₀ (half_pos hδ)]
    exact le_max_right _ _
  obtain ⟨D,hD,hd⟩ := h F (2*d+1) hF (by positivity) 0
  refine ⟨C*F+D,add_nonneg (mul_nonneg hC (zero_le_one.trans hF)) hD,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (D*(tourFactor d+1)/(δ/2))]
    with A hA ha
  have h₂ : D*(tourFactor d+1) ≤ δ/2*A := by
    rw [mul_comm (δ/2)]
    exact (div_le_iff₀ (half_pos hδ)).mp ha
  intro c
  have he : OnEvents (inputs c.Λ) (sweepBound c P d A C D F) := by
    apply OnEvents.of_ae (sweepBound_measurable _ _ _ _ _ _ _)
    filter_upwards [(hd c 0 (LipschitzWith.const 0) false 0 0 A hA).2] with ω hω
    filter_upwards [hω] with L hL
    exact fun N V => hL _ _ (by positivity) (by positivity)
  apply he.tail.eventual_mono
  filter_upwards [eventually_gt_atTop 0] with N hn
  intro ω hω X hb
  have hv := variation_ge c X N
  apply (high_swept hA.le hb hn d P ω).trans
  exact (hω _ (tourFactor_large hv d) N (variation c X N)).trans
    (compression_arithmetic hD hF hA h₁ h₂ hn hv)

theorem ordinary_bound (hs : Spacing J P) (hδ : 0 < δ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {U : Ultrafilter ℕ} {a : ℕ → Setup} {κ K : ℝ},
      Hull.Supports (U:Filter ℕ) a P κ K → 0 ≤ κ →
      ∃ f : ℝ, 0 ≤ f ∧ ∀ᶠ n in (U:Filter ℕ),
        OnEvents (inputs (a n).Λ) (fun N ω => ∀ X, steps X → (atRow (a n) X 0).natAbs ≤ N →
          Budget (a n) P ω X N κ f (G*N + δ*variation (a n) X N)) := by
  let d := 4*J
  let ε := δ / (tourFactor d+19)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε*(tourFactor d+19) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨G,hG,hg⟩ := compression_bound hs d he
  refine ⟨18*G,by positivity,?_⟩
  intro U a κ K hK hκ
  obtain ⟨A,ha,f,hf,h⟩ := (hg.and (field_bound hs hK hκ he)).exists
  refine ⟨f,hf,?_⟩
  filter_upwards [h] with n hn
  apply (hn.and (ha (a n))).eventual_mono
  filter_upwards [eventually_gt_atTop 0] with N hN
  intro ω hω X hx hb
  have hv := variation_ge (a n) X N
  have h₁ := hω.1 _ (tourFactor_large hv d) X N hx (path_tour hb hN d)
  have h₂ := hω.2 X hb
  have hz : (1:ℝ) ≤ variation (a n) X N := by exact_mod_cast hN.trans_le hv
  apply h₁.mono
  rw [Nat.cast_mul]
  unfold d at *
  linarith only [h₂,congrArg (fun y : ℝ => y*variation (a n) X N) he',
    mul_le_mul_of_nonneg_left hz he.le]

end
end KPZ.Panels
