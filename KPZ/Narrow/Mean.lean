module

public import KPZ.Narrow.Tours
public import KPZ.Lower.Light

@[expose] public section

namespace KPZ.Narrow

open MeasureTheory Set Filter Penalty Road Local Junction KPZ.Lattice
open scoped Classical
noncomputable section

variable {x y z : Point} {f : Point → ℝ} {w : List Point}
  {c : Setup} {J P T : ℕ} {ω : Inputs} {K A : ℝ}

namespace Grid

variable (g : Grid)

def budget (P : ℕ) (K : ℝ) := (1+8*toll P*K)*g.a

theorem light_mean (c : Setup) (hK : 0 < K) (hk : Lower.highMean P * span g.m ≤ K^16) (n : ℕ) :
    Integrable (g.lightList c P K n) (inputs c.Λ) ∧
      ∫ ω, g.lightList c P K n ω ∂inputs c.Λ ≤ K*g.a*(g.count n + 1:ℝ) := by
  obtain ⟨hi,he⟩ := (c.light_range P).sparse_high (k := 15) (c.light_measurable P)
    (lightBound_pos P).le hK (by decide) (fun y u hu => c.light_tail P y hu) 0 (g.b*g.count n) 1
  refine ⟨hi,he.trans ?_⟩
  rw [div_le_iff₀ (by positivity),Nat.cast_one]
  have hb : 1 ≤ (g.b:ℝ) := by exact_mod_cast (show 1 ≤ g.b by
    have := g.aspect; have := g.a_pos; omega)
  calc
    _ = Lower.highMean P * ((g.b:ℝ)*g.count n+1) := by rw [Lower.highMean,Nat.cast_mul g.b]; ring
    _ ≤ Lower.highMean P * (g.b*(g.count n+1:ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Lower.highMean_pos P).le
    _ = Lower.highMean P * span g.m * (g.a*(g.count n+1:ℝ)) := by rw [b,Nat.cast_mul]; ring
    _ ≤ K^16 * (g.a*(g.count n+1:ℝ)) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by ring

theorem allowance_mean (c : Setup) (hK : 0 < K) (hk : Lower.highMean P * span g.m ≤ K^16)
    (hs : g.Sparse c P T A) (n : ℕ) :
    Integrable (g.allowance c P T K A n) (inputs c.Λ) ∧
      ∫ ω, g.allowance c P T K A n ω ∂inputs c.Λ ≤ g.budget P K * (g.count n + 1:ℝ) := by
  obtain ⟨hi,he⟩ := g.light_mean c hK hk n
  obtain ⟨hf,hb⟩ := hs (g.count n)
  change Integrable (g.flagList c P T A n) (inputs c.Λ) at hf
  change g.b*(∫ ω, g.flagList c P T A n ω ∂inputs c.Λ) ≤ _ at hb
  have hr := (c.residual_regular P 0).int
  have ht := (c.residual_regular P (g.base (g.last n))).int
  have h₀ := (hr.sub' ht).add (integrable_const (g.fee P K * g.count n))
  have h₁ := hf.const_mul (2*g.rate P K)
  have h₂ := hi.const_mul (2*toll P)
  refine ⟨(h₀.add h₁).add h₂,?_⟩
  unfold allowance
  erw [integral_add (h₀.add h₁) h₂,integral_add' h₀ h₁,
    integral_add' (hr.sub' ht) (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_sub hr ht,c.integral_residual P 0 (g.base (g.last n)),
    integral_const_mul,integral_const_mul]
  have hp := toll_pos P
  have ha := g.a_pos
  unfold budget fee rate
  linarith only [mul_le_mul_of_nonneg_left he hp.le,mul_le_mul_of_nonneg_left hb
    (show 0 ≤ toll P*K by positivity),show 0 ≤ (1+4*toll P*K)*g.a by positivity]


open Savings Comparison

theorem chain_mean (c : Setup) (hs : Spacing J P) (ht : 0 < T)
    (hj : J ≤ g.a) (hp : T ≤ g.a) (hρ : 2*savingRadius P T < g.ρ)
    (hK : 0 < K) (hk : Lower.highMean P * span g.m ≤ K^16)
    (hA : 0 < A) (h : g.Sparse c P T A) (n : ℕ) :
    (∫ ω, upRight n (g.gain c P T A ω) ∂inputs c.Λ) ≤
      g.budget P K * (g.count n + 1:ℝ) +
        collisionRate g.q (savingBound J P T) * ((2*n:ℕ)+1:ℝ) / A := by
  obtain ⟨hi,he⟩ := g.allowance_mean c hK hk h n
  obtain ⟨hi',he'⟩ := g.repeats_mean c hs ht hρ hA n
  apply le_trans _ (add_le_add he he')
  rw [← integral_add hi hi']
  apply integral_mono_of_nonneg (ae_of_all _ (fun _ => upRight_nonneg _ _)) (hi.add hi')
  filter_upwards [balanced c] with ω hω
  exact (chain_bound (g := g) ⟨hω,hs,hj,hp,hK.le,hA.le⟩ n).trans
    (add_le_add_left (g.price_le c P T hK.le A n ω) _)

end Grid

end
end KPZ.Narrow
