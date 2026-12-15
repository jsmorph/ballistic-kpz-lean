module

public import KPZ.Comparison.Motion.Route

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}

theorem confine (hn : 0 < n) (hr : 1 ≤ r) (hp : 0 < p) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hi : Near n A i) (hQ : x ≤ D*r^p*beta n)
    (hl : |(j:ℝ)-i|/spatialWidth n*beta n ≤ F*x+G*r^p*beta n) :
    Near n ((A+F*D+G)*r^p) j := by
  have hw := spatialWidth_pos hn
  have hb := beta_pos n
  have h₀ := mul_le_mul_of_nonneg_left hQ hF
  have h₁ : |(j:ℝ)-i|/spatialWidth n ≤ (F*D+G)*r^p := by
    apply le_of_mul_le_mul_right _ hb
    linarith only [h₀,hl]
  have h₂ := hi.mono hn (le_mul_of_one_le_right hA (one_le_rpow hr hp.le))
  have h₃ := (div_le_iff₀ hw).mp h₁
  unfold Near at h₂ ⊢
  have h₄ := abs_add_le ((j:ℝ)-i) i
  rw [sub_add_cancel] at h₄
  linarith only [h₂,h₃,h₄]

theorem localizes (h : Endpoint.Hypotheses) (hq : Cone q) (hq' : 1/2 ≤ q) (he : ε ≤ 1/2)
    (hC : 0 < C) (hp : 0 < p) (hA : 1 ≤ A) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {S : Set ℝ} {n : ℝ≥0} {r : ℝ} {ρ : Timeline},
      1 ≤ n → 1 ≤ r → Master q ε C p S n r ρ → Localized S n A (H*r^p) ρ := by
  have hA' := zero_lt_one.trans_le hA
  have he' : ε ≤ 1 := by linarith
  obtain ⟨B,hB,hb⟩ := compact h hq hq' he' hC hp hA
  obtain ⟨F,G,hF,hG,hl⟩ := location h.window h.growth hq he hC hp hA'.le (le_refl (0:ℝ))
  let D := A+F*(B+2)+G
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨U,hU,hu⟩ := control (q := q) (ε := ε) h.growth hC hp hD.le hp.le
  let H := A+F*(B+4+U)+G
  have hh : D ≤ H := by unfold D H; linarith only [hF,mul_pos hF hU]
  have hh' : A ≤ H := by unfold H; linarith only [hF,hG,mul_pos hF hB,mul_pos hF hU]
  refine ⟨H,hA.trans hh',?_⟩
  intro S n r ρ hn hr hm a d i o hs
  have hn' := zero_lt_one.trans_le hn
  have hr' := zero_lt_one.trans_le hr
  have hβ := beta_pos n
  have h₀ := le_mul_of_one_le_left hβ.le (one_le_rpow hr hp.le)
  obtain ⟨k,hk,h₁⟩ := hs.bound
  have hc : Compact S n A a d i k := ⟨hs.toSlab,hs.long,hs.initial,hk⟩
  have h₂ := (abs_le.mp (hb hn hr hm hc)).2
  have h₃ : passage a d i o ρ ≤ (B+2)*r^p*beta n := by linarith only [h₀,h₁,h₂]
  have hi : Near n (A*r^(0:ℝ)) i := by simpa using hs.initial
  have ho : Near n (D*r^p) o :=
    confine hn' hr hp hA'.le hF.le hs.initial h₃ (hl hn hr hm hs.toSlab hi hs.path)
  have hi' := hs.initial.mono hn' (hh'.trans
    (le_mul_of_one_le_right (hA'.le.trans hh') (one_le_rpow hr hp.le)))
  have ho' := ho.mono hn' (mul_le_mul_of_nonneg_right hh (by positivity))
  refine ⟨hi',ho',?_⟩
  intro u h₄ j h₅ h₆ h₇
  rcases h₅.time.eq_or_lt with h₈|h₈
  · rwa [← (h₅.at_equal h₈).1]
  rcases h₆.time.eq_or_lt with h₉|h₉
  · rwa [(h₆.at_equal h₉).1]
  obtain ⟨_,h₁₀⟩ := hu hn hr hm (hs.last h₄ h₈.le h₉) j o (.inr ho)
  have h₁₁ : -(U*r^p*beta n) ≤ passage u d j o ρ :=
    estimate_floor hq he' (by positivity) h₁₀
  have h₁₂ : passage a u i j ρ ≤ (B+4+U)*r^p*beta n := by linarith only [h₀,h₃,h₇,h₁₁]
  exact confine hn' hr hp hA'.le hF.le hs.initial h₁₂
    (hl hn hr hm (hs.first h₄ h₈ h₉.le) hi h₅.path)

theorem localization (h : Endpoint.Hypotheses) (hA : 1 ≤ A) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ S : Set ℝ, S.Countable → ∀ n : ℝ≥0, 1 ≤ n →
      ∀ r : ℝ, 1 ≤ r → Except process (C*exp (-r)) (Localized S n A (C*r^p)) := by
  have hq : Cone (1/2) := ⟨by norm_num,by norm_num⟩
  obtain ⟨C,p,hC,hp,hm⟩ := master h hq (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  obtain ⟨H,hH,hl⟩ := localizes h hq le_rfl le_rfl (zero_lt_one.trans_le hC)
    (zero_lt_one.trans_le hp) hA
  refine ⟨max C H,p,hC.trans (le_max_left _ _),hp,?_⟩
  intro S hS n hn r hr
  apply ((hm S hS n hn r hr).mono
    (mul_le_mul_of_nonneg_right (le_max_left C H) (exp_pos _).le)).imp
  intro ρ hh a d i o hs
  obtain ⟨hi,ho,hj⟩ := hl hn hr hh hs
  have hn' := zero_lt_one.trans_le hn
  have hr' := zero_lt_one.trans_le hr
  have he := mul_le_mul_of_nonneg_right (le_max_right C H) (by positivity : 0 ≤ r^p)
  exact ⟨hi.mono hn' he,ho.mono hn' he,fun u hu j h₁ h₂ h₃ =>
    (hj u hu j h₁ h₂ h₃).mono hn' he⟩

end
end KPZ.Comparison.Motion
