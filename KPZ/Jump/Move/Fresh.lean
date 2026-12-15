module

public import KPZ.Jump.Move.Coupling

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

abbrev Views := Line × Duo

def fresh (τ : Time) (d a b : ℝ) (f : Line) (F : Passage) :=
  localOutput τ (a-d) (b+d) (f,F)

def views (τ : Time) (a b c e : ℝ) (w : Pair) : Views :=
  let Y := Profiles.evolve τ w
  (w.1,portion a b Y,portion c e Y)

def replace (τ : Time) (d a b c e : ℝ) (w : Pair × Passage) : Views :=
  (w.1.1,portion a b (fresh τ d a b w.1.1 w.2),portion c e (Profiles.evolve τ w.1))

@[fun_prop] theorem measurable_views (τ : Time) (a b c e : ℝ) :
    Measurable (views τ a b c e) := by unfold views;fun_prop

@[fun_prop] theorem measurable_replace (τ : Time) (d a b c e : ℝ) :
    Measurable (replace τ d a b c e) := by unfold replace fresh;fun_prop

def Fresh (σ : LineLaw) (ν : FieldLaw) (τ : Time) (d a b c e ε : ℝ) :=
  ∀ φ : Views → ℝ, Test 1 φ →
    |(∫ w, φ (views τ a b c e w) ∂(σ.prod ν : Measure Pair)) -
      ∫ w, ∫ F, φ (replace τ d a b c e (w,F)) ∂(ν : Measure Passage)
        ∂(σ.prod ν : Measure Pair)| ≤ ε

theorem Paired.fresh (h : Paired σ ν τ d a b c e ε) (hab : a ≤ b) (hce : c ≤ e)
    (hδ : 2*ε ≤ δ) : Fresh σ ν τ d a b c e δ := by
  obtain ⟨P,hP,hQ,he⟩ := h
  intro φ hφ
  have hi : Test 1 (fun w => φ (views τ a b c e w)) := hφ.comp (measurable_views _ _ _ _ _)
  have hj : Test 1 (fun w => φ (replace τ d a b c e w)) := hφ.comp (measurable_replace _ _ _ _ _ _)
  change MeasurePreserving resampled (σ.prod P : Measure Coupling)
    ((σ.prod ν : Measure Pair).prod (ν : Measure Passage)) at hQ
  rw [← integral_prod _ (hj.integrable ((σ.prod ν : Measure Pair).prod (ν : Measure Passage))),
    ← mean_map hP hi.measurable,← mean_map hQ hj.measurable]
  apply le_trans _ ((by simp : 2*1*ε ≤ 2*ε).trans hδ)
  apply (hi.comp hP.measurable).difference (hj.comp hQ.measurable) zero_le_one he
  intro w hw
  exact congrArg φ (Prod.ext rfl (Prod.ext (portion_eq hab hw.1) (portion_eq hce hw.2)))

private theorem pair_arithmetic {N L : ℕ} (ht : 1 ≤ t)
    (h₁ : C*exp (-u/2) ≤ 1/t^(L+(N+1))) (hu : 1 ≤ u) (hC : 1 ≤ C)
    (h₂ : 12*(1/t^(N+1)) ≤ 1/t^N) :
    2*(C*(↑(Fintype.card (Fin 2)):ℝ)*(t^L+1)*exp (-u) + 2*(1/t^(N+1))^2) ≤ 1/t^N := by
  have ht' := zero_lt_one.trans_le ht
  have h₃ : C*exp (-u) ≤ 1/t^(L+(N+1)) :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (zero_le_one.trans hC)).trans h₁
  have h₄ : C*exp (-u)*(t^L+1) ≤ 2*(1/t^(N+1)) := by
    refine (mul_le_mul h₃ (show t^L+1 ≤ 2*t^L by linarith [one_le_pow₀ ht (n := L)])
      (by positivity) (by positivity)).trans ?_
    rw [pow_add]
    field_simp
    exact le_rfl
  have h₅ : 1/t^(N+1) ≤ 1 := (one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ ht)).trans (by norm_num)
  rw [Fintype.card_fin,Nat.cast_ofNat]
  linarith only [h₂,h₄,mul_le_of_le_one_right (show 0 ≤ 1/t^(N+1) by positivity) h₅]

def FreshBound (σ : LineLaw) (ν : FieldLaw) (τ : Time) (d T ε : ℝ) :=
  ∀ a b c e : ℝ, a ≤ b → c ≤ e → b-a ≤ T → e-c ≤ T →
    Disjoint (Icc (a-d) (b+d)) (Icc (c-d) (e+d)) → Fresh σ ν τ d a b c e ε

theorem fresh_bound (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν) (L N : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ τ : Time, AtScale t τ →
      FreshBound σ ν τ (short t) (t^L) (1/t^N) := by
  obtain ⟨C,p,hC,_,h₀⟩ := hs 2 1
  obtain ⟨_,_,h₁⟩ := at_scale h hs
  let m := L+20
  filter_upwards [h₁ (N+1),parameter p (zero_lt_one.trans_le hC) (m+(N+1)),
    absorb 12 N,eventually_ge_atTop (1:ℝ)] with t h₁ hp ht ht' τ hτ a b c e hab hce hb hc he
  obtain ⟨u,hu,hw,hv⟩ := hp
  have ht₀ := zero_lt_one.trans_le ht'
  have h₂ := h₀ τ (hτ.small ht') u (t^m) t hu (one_le_pow₀ ht') hw (Fin 2)
  have hd : t*canonicalWidth τ = short t := by rw [hτ.width ht₀,short];field_simp
  have hm : t^m*canonicalWidth τ = t^L := by
    rw [hτ.width ht₀,show m = L+20 from rfl,pow_add]
    field_simp
  have h₃ := pairing_of_bound (h₁ τ hτ) hab hce he
    (show b ≤ a+t^m*canonicalWidth τ by linarith only [hm,hb])
    (show e ≤ c+t^m*canonicalWidth τ by linarith only [hm,hc]) hd h₂
  exact h₃.fresh hab hce (pair_arithmetic ht' hv hu hC ht)

end
end KPZ.Jump
