module

public import KPZ.Comparison.Motion.Theorem

@[expose] public section

namespace KPZ.Comparison.Perturb

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape Motion

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}
  {V : Set ℝ} {s₀ t₀ Δ : ℝ} {X Y : ℤ}
  {κ : ℝ≥0} {m : ℕ}
  {a' d' : ℝ} {i' o' : ℤ}

theorem near_compact (h : Region q ε A C p H S n r ρ) (hc : Compact S n A a d i o) :
    Near n (H*r^p) i ∧ Near n (H*r^p) o := by
  have hh (j : ℤ) (hj : Near n A j) : Near n (H*r^p) j := by
    have hp : Compact S n A a d j j := ⟨hc.toSlab,hc.long,hj,hj⟩
    exact (h.localized (Problem.fixed hp (h.coherent.wait hc.start hc.finish j))).1
  exact ⟨hh i hc.leftSite,hh o hc.rightSite⟩

theorem compact_bound (hh : Endpoint.Hypotheses) (hq : Cone q) (hq' : 1/2 ≤ q)
    (he : ε ≤ 1) (hA : 1 ≤ A) (hC : 1 ≤ C) (hp : 1 ≤ p) :
    ∃ B F : ℝ, 0 < B ∧ 0 < F ∧ ∀ {S : Set ℝ} {n : ℝ≥0} {r : ℝ} {ρ : Timeline},
      Region q ε A C p H S n r ρ → ∀ {a d : ℝ} {i o : ℤ},
      Compact S n A a d i o → |passage a d i o ρ| ≤ B*r^F*beta n := by
  obtain ⟨E,P,hE,hP,he'⟩ := price (A := A) (H := H) hh hq hq' he hC hp
    (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ A+A) hA) (le_refl (0:ℝ))
  have hE' := zero_lt_one.trans_le (hC.trans hE)
  have hP' := zero_lt_one.trans_le (hp.trans hP)
  obtain ⟨B,hB,hb⟩ := cost_scale_bound hh.growth hP'
  refine ⟨E*B,P,mul_pos hE' hB,hP',?_⟩
  intro S n r ρ h a d i o hc
  have hv := hc.width hA (zero_lt_one.trans_le h.horizon)
  have hs := spatialWidth_mono hc.duration_pos (show duration a d ≤ spanScale a d from le_max_right _ _)
  have h₁ := hv.trans (mul_le_mul_of_nonneg_left hs (by have := zero_lt_one.trans_le hA; positivity))
  have h₂ := he' h hc.toSlab (Or.inl (near_compact h hc).1) (o := o) (by simpa using h₁)
  have h₃ := hb n _ h.horizon (spanScale_one a d) (hc.bound h.horizon) r h.tail
  exact h₂.trans ((mul_le_mul_of_nonneg_left h₃ hE'.le).trans_eq (by ring))

theorem long_price (hh : Endpoint.Hypotheses) (hq : Cone q) (hq' : 1/2 ≤ q)
    (he : ε ≤ 1) (hC : 1 ≤ C) (hp : 1 ≤ p) (hD : 1 ≤ D) (hG : 0 ≤ G) :
    ∃ B F : ℝ, 1 ≤ B ∧ 1 ≤ F ∧ ∀ {S : Set ℝ} {n : ℝ≥0} {r : ℝ} {ρ : Timeline},
      Region q ε A C p H S n r ρ → ∀ {a d : ℝ} {i o : ℤ} {U : ℝ}, Slab S n a d →
      Near n (H*r^p) i ∨ Near n (H*r^p) o → bracket n (duration a d) r ≤ U →
      B*U^F ≤ duration a d → |(o:ℝ)-i| ≤ D*U^G*spatialWidth (duration a d) →
      reaches false (ρ (a,d)) i o ∧ |passage a d i o ρ| ≤ B*U^F*beta (duration a d) := by
  obtain ⟨J,P,δ,hJ,_,hδ,h₀⟩ := poly_shape hh.window hh.angle hD hG
  obtain ⟨T,h₁⟩ := eventually_atTop.mp h₀
  obtain ⟨E,Q,hE,_,h₂⟩ := estimate_upper hh.window hh.angle hq' he hD hG
  let B := (T:ℝ)+2+C+E
  let F := max (1/δ) (max p Q)
  have hB : C+E ≤ B := by unfold B; linarith [T.coe_nonneg]
  have hc := zero_lt_one.trans_le hC
  have hB' : 1 ≤ B := by linarith
  have hP : p ≤ F := (le_max_left _ _).trans (le_max_right _ _)
  have hQ : Q ≤ F := (le_max_right _ _).trans (le_max_right _ _)
  have hF := hp.trans hP
  refine ⟨B,F,hB',hF,?_⟩
  intro S n r ρ h a d i o U hs hi hu ht hz
  have h₃ := h.tail.trans (bracket_ge n (duration a d) r)
  have hu' := h₃.trans hu
  have hu₀ := zero_lt_one.trans_le hu'
  have hf := zero_lt_one.trans_le hF
  have h₄ : T ≤ duration a d ∧ U ≤ (duration a d:ℝ)^δ := by
    by_contra hn
    have ht' := (large_parameter hδ (show 1/δ ≤ F from le_max_left _ _) hu' hn)
    have ht₀ : (T:ℝ)+1 < B := by unfold B; linarith
    exact (mul_lt_mul_of_pos_right ht₀ (by positivity : 0 < U^F)).not_ge (ht.trans ht')
  have h₅ : 1 ≤ duration a d := by
    rw [← NNReal.coe_le_coe,NNReal.coe_one]
    exact (one_le_mul_of_one_le_of_one_le hB' (one_le_rpow hu' hf.le)).trans ht
  have ha := h.bound hs hi
  rw [show spanScale a d = duration a d from max_eq_right h₅] at ha
  have h₆ := (h₁ _ h₄.1 _ hu' h₄.2).1
  have h₇ : |(o:ℝ)-i| ≤ q*duration a d := by
    linarith only [hz,h₆,mul_le_mul_of_nonneg_right hq' (duration a d).coe_nonneg,
      (duration a d).coe_nonneg]
  have h₈ : C*bracket n (duration a d) r ≤ B*U^F := by
    have h₉ : U ≤ U^F := by simpa using rpow_le_rpow_of_exponent_le hu' hF
    exact mul_le_mul (by linarith) (hu.trans h₉) (zero_le_one.trans h₃) (zero_le_one.trans hB')
  refine ⟨ha.truePath h₇ (h₈.trans ht),?_⟩
  have hb := beta_pos (duration a d)
  have hr := zero_lt_one.trans_le h₃
  have h₉ : 0 ≤ C*costScale n (duration a d) r p := by unfold costScale; positivity
  have h₁₀ := h₂ _ hs.duration_pos U hu' _ _ _ _ _ h₉ hz ha
  have h₁₁ := estimate_floor hq he h₉ ha
  have h₁₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((rpow_le_rpow hr.le hu (zero_le_one.trans hp)).trans
      (rpow_le_rpow_of_exponent_le hu' hP)) hc.le) hb.le
  have h₁₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hu' hQ) hE.le) hb.le
  have h₁₄ := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ U^F*beta (duration a d))
  unfold costScale at h₁₀ h₁₁
  unfold passage
  rw [abs_le]
  constructor <;> linarith only [h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,
    show 0 < E*U^F*beta (duration a d) by positivity]

end
end KPZ.Comparison.Perturb
