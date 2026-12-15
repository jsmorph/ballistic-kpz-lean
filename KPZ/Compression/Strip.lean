module

public import KPZ.Compression.Cubic
public import KPZ.StripBounds

@[expose] public section

namespace KPZ.Compression

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

variable {b m K s γ τ : ℝ} {n : ℕ}

theorem compress_test (hs : 0 ≤ s) (hτ : τ ≤ 1)
    (ht : (n : ℝ)*(1-τ) = γ*s) (hg : K+16*|m|+1 ≤ γ*(profile b - m*b))
    {rs : List History} (hl : rs.length = n) (h : RareTest b K s rs) :
    Fast 0 (b*τ) ((8+|b| * γ)*s) (-m) ((profile b - m*b) * (n*τ) + 1*s) rs := by
  obtain ⟨x,y,k,hk,hv⟩ := h
  subst n
  refine ⟨x,y,k,hk.widen ?_,?_⟩
  · intro i hi
    rw [zero_add,zero_add,show b*i - b*τ*i = b*(i*(1-τ)) by ring,abs_mul,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg i) (sub_nonneg.mpr hτ))]
    have hle : (i : ℝ)*(1-τ) ≤ γ*s := ht ▸
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (sub_nonneg.mpr hτ)
    linarith [mul_le_mul_of_nonneg_left hle (abs_nonneg b)]
  · have hx := mem_band.mp hk.1
    have hy := mem_band.mp hk.2.1
    have he : |((y : ℝ) - x) - b*rs.length| ≤ 16*s := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hy).1,(abs_le.mp hy).2]
    have hm : m*(((y : ℝ)-x) - b*rs.length) ≤ |m| * (16*s) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left he (abs_nonneg _))
    have hcost := mul_le_mul_of_nonneg_right hg hs
    rw [mul_right_comm γ,← ht] at hcost
    linarith

theorem compressed_prob (hs : 0 ≤ s) {u : ℝ≥0} (hu : u ≤ 1)
    (ht : (n : ℝ)*(1-u) = γ*s) (hg : K+16*|m|+1 ≤ γ*(profile b - m*b)) :
    stripProb u n 0 b (8*s) (rareSet 0 b K s n) ≤
      stripProb u n 0 (b*u) ((8+|b| * γ)*s)
        (fastSet 0 (b*u) ((8+|b| * γ)*s) (-m) ((profile b - m*b) * (n*u : ℝ) + 1*s) n) := by
  obtain ⟨B,hB,hB'⟩ := ((eventually_covers 0 b (8*s) n).and
    (eventually_covers 0 (b*u) ((8+|b| * γ)*s) n)).exists
  rw [stripProb_rare u hB,stripProb_fast u hB']
  exact measureReal_mono (fun ω h =>
    compress_test hs (NNReal.coe_le_coe.mpr hu) ht hg (slices_length ω B) h)

theorem chance_sq {s a : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) (hn : s^3 ≤ n)
    {u : ℝ≥0} (hu : 1/2 ≤ (u : ℝ)) (hu' : u ≤ 1)
    (ht : (u : ℝ) = 1 - γ*a*s/n) (hg : K+16*|m|+1 ≤ γ*(profile b - m*b)) :
    crossingChance b K (a*s) n ^ 2 ≤ exp (2*(17*a)*(γ*a)^2) *
      stripProb u n 0 (b*u) ((8+|b| * γ)*(a*s))
        (fastSet 0 (b*u) ((8+|b| * γ)*(a*s)) (-m)
          ((profile b - m*b) * (n*u : ℝ) + 1*(a*s)) n) := by
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hn' : (s : ℝ)^3 ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn'
  have htime : (n : ℝ)*(1-u) = γ*(a*s) := by
    rw [ht,sub_sub_cancel,mul_div_cancel₀ _ hnpos.ne',mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (compressed_prob (by positivity) hu' htime hg) (exp_pos _).le)
  let D : Fin n → Box := bands 0 b (8*(a*s))
  have hD : ∀ i, ((D i).card : ℝ) ≤ 17*a*s := by
    intro i
    exact (card_band _ (by positivity)).trans
      (by linarith [one_le_mul_of_one_le_of_one_le ha' hs'])
  rw [crossingChance,Nat.cast_mul,stripProb_eq,stripProb_eq]
  exact cubic_comparison (by positivity) hn' (by positivity) hD hu ht _

theorem cubic_compression (γ : ℝ) (hγ : 0 ≤ γ) :
    ∀ᶠ s : ℕ in atTop, ∃ u : ℝ≥0, 1/2 ≤ (u : ℝ) ∧ u ≤ 1 ∧
      (u : ℝ) = 1 - γ*s/(s^3 : ℕ) := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*γ))] with s hs he
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hu : γ*s/(s^3 : ℕ) ≤ (1/2 : ℝ) := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have hl : 2*γ ≤ (s : ℝ)^2 := he.trans (by nlinarith)
    linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg s)]
  let u := 1 - γ*s/(s^3 : ℕ)
  have hu' : 1/2 ≤ u := by unfold u; linarith
  have hu'' : u ≤ 1 := sub_le_self _ (by positivity)
  exact ⟨⟨u,by linarith⟩,hu',hu'',rfl⟩

theorem cubic_rare {a : ℕ} (ha : 1 ≤ a) (hb : |b| < 1) (hm : m ∈ Set.Icc (slopePlus b) (slopeMinus b))
    (hf : FastStrip b m) (hK : 0 ≤ K) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ s : ℕ in atTop, crossingChance b K (a*s) (s^3) < p := by
  have hrate := speed_pos.trans_le (support_rate hb hm)
  let γ := (K+16*|m|+1)/(profile b - m*b)
  have hγ : 0 < γ := by unfold γ; positivity
  have hg : K+16*|m|+1 ≤ γ*(profile b - m*b) :=
    (div_mul_cancel₀ _ hrate.ne').symm.le
  have ht := hf (8+|b| * γ) 1 1 (p^2/exp (2*(17*a)*(γ*a)^2)) (by positivity)
    zero_lt_one zero_lt_one (by positivity)
  have ht' : Tendsto (fun s : ℕ => a*s) atTop atTop :=
    tendsto_atTop_mono (fun s => Nat.le_mul_of_pos_left s ha) tendsto_id
  filter_upwards [ht'.eventually ht,cubic_compression (γ*a) (by positivity),
    eventually_ge_atTop 1] with s hs hc hl
  obtain ⟨u,hu,hu',he⟩ := hc
  have hx : s^3 ≤ (a*s)^3 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ ha) _
  have hp' := hs (s^3) (Nat.one_le_pow _ s hl) (by
    rw [one_mul]; exact_mod_cast hx) u hu hu'
  simp only [Nat.cast_mul] at hp'
  have h := (chance_sq hl ha le_rfl hu hu' he hg).trans_lt
    ((lt_div_iff₀' (exp_pos _)).mp hp')
  exact lt_of_not_ge fun hn => h.not_ge (pow_le_pow_left₀ hp.le hn _)

end
end KPZ.Compression
