module

public import KPZ.Comparison.Gain

@[expose] public section

namespace KPZ.Comparison

open MeasureTheory Penalty
noncomputable section

variable {S : Finset Point} {a b c : Corner} {z : Point} {n : ℕ}
  {ν : Measure (Level n)} {ρ : Measure Bool} {μ : Measure (Level (n+1))}
  {s T : ℝ}

def rate (T : ℝ) := min 1 T / 65536

theorem rate_nonneg (h : 0 ≤ T) : 0 ≤ rate T := by unfold rate; positivity

theorem rate_le (T : ℝ) : rate T ≤ 1/65536 := by
  unfold rate
  gcongr
  exact min_le_left _ _

theorem rate_step (h : 0 ≤ T) (s : ℝ) :
    rate (T+s^2) ≤ rate T + (min 1 s)^2/65536 := by
  rcases le_total 1 s with hs | hs
  · rw [min_eq_left hs]
    linarith [rate_nonneg h,rate_le (T+s^2)]
  rw [min_eq_right hs]
  unfold rate
  rcases le_total 1 T with hT | hT
  · rw [min_eq_left hT]
    linarith [min_le_left (1:ℝ) (T+s^2),sq_nonneg s]
  rw [min_eq_right hT]
  linarith [min_le_right (1:ℝ) (T+s^2)]

def Covers (S : Finset Point) (a b : Corner) :=
  ∀ ⦃z⦄, Inside a b z → z ∈ S

theorem Covers.left (h : Covers S a b) (hc : Before c b) : Covers S a c :=
  fun _ hz => h (.of_before hz.left (hz.right.trans hc))

theorem Covers.right (h : Covers S a b) (hc : Before a c) : Covers S c b :=
  fun _ hz => h (.of_before (hc.trans hz.left) hz.right)

def Lower (ν : Measure (Level n)) (T : ℝ) :=
  ∀ ⦃S a b⦄, Before a b → Covers S a b →
    rate T * shape a b - 2^n/16 ≤ mean ν S a b

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]

theorem Lower.insert (h : Lower ν T) (hT : 0 ≤ T)
    (hm : MeasurePreserving (Function.uncurry raise) (ρ.prod ν) μ)
    (hs : 0 < s) (hu : s ≤ 1) (hp : s^3 ≤ 8192*ρ.real {true}*((2:ℝ)^n)^2)
    (hab : Before a b) (hc : Covers S a b) (hd : 0 < shape a b)
    (hh : 2048*2^n ≤ s^2*(b.1-a.1)) :
    rate T * (shape a b - s^2*(b.1-a.1)/8) - 2^n/8 + 2^n/2 ≤ mean μ S a b := by
  have hw : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have ht : band a b s ⊆ S := fun _ hz => hc (band_split hab.1 hd hu hz).1
  have he := hit_probability ht (band_density hw hs hu hp hh)
  have h₁ := rate_nonneg hT
  apply mean_bonus hm he
  · have hx : 0 < b.1-a.1 := sub_pos.mpr hab.1
    have hl : 0 ≤ rate T * s^2*(b.1-a.1) := by positivity
    linarith [h hab hc]
  rintro v ⟨z,hz,hv⟩
  obtain ⟨hi,hl⟩ := band_split hab.1 hd hu hz
  apply le_trans _ (through_gain hi hv)
  linarith [mul_le_mul_of_nonneg_left hl h₁,
    h hi.left (hc.left hi.right), h hi.right (hc.right hi.left)]

theorem Lower.medium (h : Lower ν T) (hT : 0 ≤ T)
    (hm : MeasurePreserving (Function.uncurry raise) (ρ.prod ν) μ)
    (hs : 0 ≤ s) (hp : s^3 = 8192*ρ.real {true}*((2:ℝ)^n)^2)
    (hab : Before a b) (hc : Covers S a b)
    (hh : 2048*2^n ≤ (min 1 s)^2*(b.1-a.1))
    (hh' : (min 1 s)^2*(b.1-a.1) ≤ 4096*2^n) :
    rate (T+s^2) * shape a b ≤ mean μ S a b := by
  by_cases hd : 0 < shape a b
  · have ht : 0 < min 1 s := by
      rcases (show 0 ≤ min 1 s by positivity).eq_or_lt with he | he
      · rw [← he] at hh
        have : (0:ℝ) < 2^n := by positivity
        linarith
      exact he
    have hp' : (min 1 s)^3 ≤ 8192*ρ.real {true}*((2:ℝ)^n)^2 := by
      rw [← hp]
      gcongr
      exact min_le_right _ _
    apply le_trans _ (h.insert hT hm ht (min_le_left _ _) hp' hab hc hd hh)
    have hl : shape a b ≤ b.1-a.1 := merit_le (sub_pos.mpr hab.1) _
    have hx := mul_le_mul_of_nonneg_left hl (sq_nonneg (min 1 s))
    have hy := mul_le_mul_of_nonneg_right (rate_le T) (show
        0 ≤ (min 1 s)^2*(b.1-a.1) from mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hab.1.le))
    linarith [mul_le_mul_of_nonneg_right (rate_step hT s) hd.le]
  exact (mul_nonpos_of_nonneg_of_nonpos (rate_nonneg (by positivity))
    (not_lt.mp hd)).trans (mean_nonneg μ S a b)

theorem bisect {q d r : ℝ} (hd : 0 < d)
    (h : ∀ ⦃a b⦄, Before a b → Covers S a b → d ≤ q*(b.1-a.1) →
      q*(b.1-a.1) ≤ 2*d → r * shape a b ≤ mean ν S a b)
    (hab : Before a b) (hc : Covers S a b) (hh : d ≤ q*(b.1-a.1)) :
    r * shape a b ≤ mean ν S a b := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (q*(b.1-a.1)/d) (by norm_num : (1:ℝ) < 2)
  replace hk := ((div_lt_iff₀ hd).mp hk).le
  induction k generalizing a b with
  | zero =>
    rw [pow_zero,one_mul] at hk
    exact h hab hc hh (by linarith)
  | succ k ih =>
    by_cases hl : q*(b.1-a.1) ≤ 2*d
    · exact h hab hc hh hl
    rw [pow_succ] at hk
    have ha : Before a (center a b) := by
      simp only [Before,center]
      constructor <;> linarith [hab.1,hab.2]
    have hb : Before (center a b) b := by
      simp only [Before,center]
      constructor <;> linarith [hab.1,hab.2]
    apply le_trans _ (mean_add ha hb)
    rw [← shape_halves a b,mul_add]
    exact add_le_add (ih ha (hc.left hb) (by simp only [center]; linarith)
      (by simp only [center]; linarith))
      (ih hb (hc.right ha) (by simp only [center]; linarith) (by simp only [center]; linarith))

theorem Lower.step (h : Lower ν T) (hT : 0 ≤ T) (hs : 0 ≤ s)
    (hp : s^3 = 8192*ρ.real {true}*((2:ℝ)^n)^2)
    (hm : MeasurePreserving (Function.uncurry raise) (ρ.prod ν) μ) :
    Lower μ (T+s^2) := by
  intro S a b hab hc
  rw [pow_succ (2:ℝ) n]
  have hw : (0:ℝ) < 2^n := by positivity
  by_cases hh : 2048*2^n ≤ (min 1 s)^2*(b.1-a.1)
  · apply le_trans (sub_le_self _ (by positivity))
    refine bisect (by positivity) ?_ hab hc hh
    intro x y hx hy hl hu
    exact h.medium hT hm hs hp hx hy hl (by linarith)
  by_cases hd : 0 < shape a b
  · apply le_trans _ (mean_step hm S a b)
    have hx : shape a b ≤ b.1-a.1 := merit_le (sub_pos.mpr hab.1) _
    linarith [mul_le_mul_of_nonneg_right (rate_step hT s) hd.le,
      mul_le_mul_of_nonneg_left hx (sq_nonneg (min 1 s)),h hab hc]
  exact (sub_le_self _ (by positivity)).trans
    ((mul_nonpos_of_nonneg_of_nonpos (rate_nonneg (by positivity))
      (not_lt.mp hd)).trans (mean_nonneg μ S a b))

theorem Layers.lower {ν : Measure (Level n)} (h : Layers n T ν) : Lower ν T := by
  induction h with
  | zero μ =>
    intro S a b _ _
    norm_num [rate]
    linarith [mean_nonneg μ S a b]
  | next h hs hp hm ih => exact ih.step h.nonneg hs hp hm

end
end KPZ.Comparison
