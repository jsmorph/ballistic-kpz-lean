module

public import KPZ.Comparison.Perturb.Both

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
  {J : ℝ}

theorem Ready.restrict (h₀ : Ready A R U J V n h ρ) (hS : S ⊆ V) : Ready A R U J S n h ρ := by
  have hx {a d : ℝ} {i o : ℤ} (hc : Compact S n A a d i o) : Compact V n A a d i o :=
    ⟨hc.toSlab.mono hS,hc.long,hc.leftSite,hc.rightSite⟩
  exact ⟨h₀.compact,h₀.size,h₀.cost,⟨fun ha hd => h₀.coherent.wait (hS ha) (hS hd),
    fun ha hd he => h₀.coherent.join (hS ha) (hS hd) (hS he)⟩,
    fun hc => h₀.short (hx hc),fun hc => h₀.initial (hx hc),fun hc => h₀.old (hx hc),
    fun hs => h₀.change (hs.mono hS),fun hp ht => h₀.move (hp.mono hS) (ht.mono hS)⟩

theorem perturbation (h : Endpoint.Hypotheses) (hA : 1 ≤ A) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ S : Set ℝ, S.Countable → ∀ n : ℝ≥0, 1 ≤ n →
      ∀ r : ℝ, 1 ≤ r → Except process (C*exp (-r)) (Perturbed A C p S n r) := by
  have hq : Cone (1/2) := ⟨by norm_num,by norm_num⟩
  obtain ⟨J,ε,κ,hs,hw⟩ := choose_step h.angle h.loss hq
  obtain ⟨C,p,H,hC,hp,_,hh⟩ := region h hq le_rfl hs.pos (by linarith only [hs.small]) hA
  obtain ⟨D,G,hD,hG,hm⟩ := moving (H := H) h hs le_rfl hw hA hC hp
  obtain ⟨B,F,hB,hF,hu⟩ := prepare (H := H) h hq le_rfl (by linarith only [hs.small])
    hA hC hp (hC.trans hD) (zero_le_one.trans (hp.trans hG))
  let L := max C (20*A*B^2)
  have hL : C ≤ L := le_max_left _ _
  have hL' : 20*A*B^2 ≤ L := le_max_right _ _
  refine ⟨L,F*2,hC.trans hL,by linarith,?_⟩
  intro S hS n hn r hr
  obtain ⟨V,hV,h₀,h₁⟩ := integer_closure hS
  obtain ⟨W,hW,h₂,h₃⟩ := stable hV κ
  apply ((hh W hW n hn r hr).mono (mul_le_mul_of_nonneg_right hL (exp_pos _).le)).imp
  intro ρ hv t a d a' d' i o i' o' ht hp'
  have hb := ((hu hv (hm h₃ hv) t ht).restrict h₂).both ht h₁ (hp'.mono h₀)
  have hr' := zero_lt_one.trans_le (hr.trans (bracket_ge n t r))
  rw [mul_pow,← Real.rpow_mul_natCast hr'.le,Nat.cast_ofNat,← mul_assoc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL' (by positivity))
    (beta_pos _).le)

end
end KPZ.Comparison.Perturb
