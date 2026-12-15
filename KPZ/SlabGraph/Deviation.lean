module

public import KPZ.SlabGraph.Inner

@[expose] public section

namespace KPZ.SlabGraph

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields BoxBounds Comparison.Endpoint
noncomputable section

variable {n s : ℕ} {a b A u v C D K q δ ε : ℝ} {x y : ℤ}

open Barrier
variable {m : ℕ} {ω : Slice}

open Response
variable {γ δ₀ p ξ : ℝ}

private theorem amplify (hδ : 0 < δ) :
    ∀ᶠ s : ℕ in atTop, ∀ u : ℝ, 1 ≤ u → exp (-((s:ℝ)^δ*u)) ≤ exp (-u)/(s:ℝ)^2 := by
  filter_upwards [polynomial_decay hδ (show (0:ℝ)<1/2 by norm_num) 1 0 2,
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
    with s hh hs u hu
  simp only [pow_zero,one_mul] at hh
  change 2 ≤ (s:ℝ)^δ at hs
  rw [div_eq_mul_one_div]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (exp_pos (-u)).le)
  rw [← exp_add]
  exact exp_le_exp.mpr (by nlinarith)

private theorem large_error (he : 0 < ε)
    (hδ : δ*q < γ*(1/10)) :
    ∀ᶠ s : ℕ in atTop, ∀ u D a : ℝ, 1 ≤ u → 1 ≤ D → 0 < a → (s:ℝ)^γ ≤ u*D →
      K*((s:ℝ)^δ*u)^q*a*D^(1/10:ℝ) ≤ ε*allowance q D u * a := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hδ)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (K/ε),eventually_gt_atTop 0] with s hs hs' u D a hu hd ha h
  have hs₀ := Nat.cast_pos (α:=ℝ) |>.mpr hs'
  have hu' := zero_lt_one.trans_le hu
  have hd' := zero_lt_one.trans_le hd
  change K/ε ≤ (s:ℝ)^(γ*(1/10)-δ*q) at hs
  rw [rpow_sub hs₀,div_le_div_iff₀ he (by positivity)] at hs
  have h₁ := rpow_le_rpow (by positivity) h (show (0:ℝ) ≤ 1/10 by norm_num)
  rw [← rpow_mul hs₀.le,mul_rpow hu'.le hd'.le] at h₁
  rw [mul_rpow (by positivity) hu'.le,← rpow_mul hs₀.le,
    show K*((s:ℝ)^(δ*q)*u^q)*a*D^(1/10:ℝ) =
      (K*(s:ℝ)^(δ*q)) * (u^q*a*D^(1/10:ℝ)) by ring]
  apply (mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_right h₁ he.le))
    (by positivity)).trans
  have h₂ : D^(1/10:ℝ)*D^(1/10:ℝ) ≤ D^(1/4:ℝ) := by
    rw [← rpow_add hd']
    exact rpow_le_rpow_of_exponent_le hd (by norm_num)
  have h₃ : u^q*u^(1/10:ℝ) ≤ u^(q+1/4) := by
    rw [← rpow_add hu']
    exact rpow_le_rpow_of_exponent_le hu (by linarith)
  unfold allowance
  apply le_trans (b := ε*((D^(1/10:ℝ)*D^(1/10:ℝ))*(u^q*u^(1/10:ℝ)))*a) (by exact le_of_eq (by ring))
  gcongr

private theorem local_tail (hb : b < 1) (hq : 8 ≤ q) (hC : 1 ≤ C) (he : 0 < ε) (A : ℝ) :
    ∀ᶠ s : ℕ in atTop, ∀ a, Scale A s a → CenteredEstimate s a b q C → ∀ x : ℤ, |(x:ℝ)| ≤ b*s →
      ∀ u : ℝ, 1 ≤ u → Except (clocks s) (10*exp (-u)/(s:ℝ)^2) fun ω =>
        |Q0 s 0 x ω - B s x| ≤ ε*allowance q (1+B s x/a) u * a := by
  obtain ⟨ξ,K,p,_,hξ,hK,hp,ht⟩ := Centered.strong_tail
  let γ := 1/(100*(p+1))
  have hg : 0 < γ := by unfold γ; positivity
  have hgp : γ*(100*(p+1)) = 1 := div_mul_cancel₀ _ (by positivity)
  have hg₁ : γ ≤ 1/10 := by unfold γ; rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  have hg₂ : 2*γ*p+γ/2 < 1/20 := by linarith only [hgp,hg]
  let δ := γ/(20*q)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ ≤ γ := div_le_self hg.le (by linarith)
  have hδ₂ : δ*q < γ*(1/10) := by
    have ht : δ*(20*q) = γ := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [near_price hb A hg₁,small_error hK hp he hξ hg₂,
    large_error (K := exp 1*C*3^q) he hδ₂,amplify hδ,(tendsto_natCast_atTop_atTop (R:=ℝ≥0)).eventually ht]
    with s hn hs hl hf ht a ha hc x hx u hu
  let D := 1+B s x/a
  have hd : 1 ≤ D := le_add_of_nonneg_right (div_nonneg (B_nonneg _ _) ha.pos.le)
  have ht₀ := one_le_rpow ha.base hδ.le
  have hv₀ := one_le_mul_of_one_le_of_one_le ht₀ hu
  have hprob : 10*exp (-((s:ℝ)^δ*u)) ≤ 10*exp (-u)/(s:ℝ)^2 := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hf _ hu) (by norm_num)
  rcases le_or_gt ((s:ℝ)^γ) (u*D) with h|h
  · apply ((hc.tail hq hC ha.pos hx hv₀).mono
      ((le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 10)).trans hprob)).imp
    exact fun _ hω => hω.trans (hl _ _ _ hu hd ha.pos h)
  have h₁ := (le_mul_of_one_le_right (zero_le_one.trans hu) hd).trans h.le
  have h₂ := (le_mul_of_one_le_left (zero_le_one.trans hd) hu).trans h.le
  have ht' := ht _ hv₀ x (by simpa using hn _ ha _ hx h₂)
  apply le_trans _ (ht'.trans hprob)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  apply lt_of_le_of_lt _ (lt_of_not_ge hω)
  have h₃ := hs _ _ ha _ h₂ _ hv₀ (mul_le_mul (rpow_le_rpow_of_exponent_le ha.base hδ₁)
    h₁ (zero_le_one.trans hu) (by positivity))
  apply h₃.trans
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he.le
    (one_le_mul_of_one_le_of_one_le (one_le_rpow hd (by norm_num : (0:ℝ) ≤ 1/4))
      (one_le_rpow hu (by linarith)))) ha.pos.le

theorem edge_deviation (hb : b < 1) (hq : 8 ≤ q) (hC : 1 ≤ C) (he : 0 < ε) (A : ℝ) :
    ∀ᶠ s : ℕ in atTop, ∀ m, 20*s ≤ m → ∀ a, Scale A s a → CenteredEstimate s a b q C →
      ∀ x y : ℤ, |(y:ℝ)-x| ≤ b*s → ∀ u : ℝ, 1 ≤ u →
      Except (clocks s) (11*exp (-u)/(s:ℝ)^2) fun ω =>
        |edge s m a x y ω - reference s a x y| ≤ ε*allowance q (1+reference s a x y) u := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<45/100)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [local_tail hb hq hC he A,edge_or_long,ht.eventually_ge_atTop (20/ε)]
    with s hl ho hs m hm a ha hc x y hx u hu
  have hh := (hl _ ha hc (y-x) (by rwa [Int.cast_sub]) u hu).pull
    (relabel_clocks (Equiv.addRight x) s)
  have hd := (hh.and (ho m hm a x y u)).and (Except.of_ae
    ((finite_depth s).mono fun _ hω => hω x))
  apply (hd.mono (d := 11*exp (-u)/(s:ℝ)^2) (by ring_nf; exact le_rfl)).imp
  rintro ξ ⟨⟨h₁,h₂⟩,h₃⟩
  have ha' := ha.pos
  rw [Q0_shift,zero_add,sub_add_cancel] at h₁
  have he₁ : |Q0 s x y ξ / a - reference s a x y| ≤ ε*allowance q (1+reference s a x y) u := by
    rw [reference,← sub_div,abs_div,abs_of_pos ha',div_le_iff₀ ha']
    exact h₁
  rcases h₂ with h₂|h₂
  · rwa [h₂]
  rw [abs_le] at he₁ ⊢
  refine ⟨he₁.1.trans (sub_le_sub ?_ le_rfl),?_⟩
  · rw [edge,Q0,NNReal.coe_natCast]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (scoreIn_le m y h₃) _) ha'.le
  have hr := reference_nonneg ha' s x y
  have hd : 1 ≤ (1+reference s a x y) ^ (1/4:ℝ) :=
    one_le_rpow (le_add_of_nonneg_right hr) (by norm_num)
  have hv : u ≤ allowance q (1+reference s a x y) u :=
    (self_le_rpow_of_one_le hu (by linarith : 1 ≤ q+1/4)).trans
      (le_mul_of_one_le_left (by positivity) hd)
  apply (sub_le_self _ hr).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hv he.le)
  rw [edge,div_le_iff₀ ha']
  have h₄ := (div_le_iff₀ he).mp (le_trans hs ha.lower)
  have h₅ := mul_le_mul speed_ten h₂ (Nat.cast_nonneg _) (by norm_num)
  linarith only [h₅,mul_le_mul_of_nonneg_right h₄ (zero_le_one.trans hu),
    Nat.cast_nonneg (α := ℝ) (scoreIn m x y ξ)]

end

end KPZ.SlabGraph
