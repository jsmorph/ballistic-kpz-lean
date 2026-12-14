module

public import KPZ.LayerError

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Real Filter Topology
noncomputable section

variable {Λ m n : ℕ} {p : ℝ} {x y : ℤ}

def bestMean (Λ n : ℕ) (p : ℝ) :=
  (window 0 n).sup' ⟨0, by simp⟩ fun y => mean Λ n y + p*y

theorem mean_le_best (Λ : ℕ) (p : ℝ) (h : x.natAbs ≤ n) :
    mean Λ n x + p*x ≤ bestMean Λ n p :=
  Finset.le_sup' (s := window 0 n) (fun y => mean Λ n y + p*y) (b := x) (by simpa)

theorem bestMean_attained (Λ n : ℕ) (p : ℝ) :
    ∃ y : ℤ, y.natAbs ≤ n ∧ bestMean Λ n p = mean Λ n y + p*y := by
  obtain ⟨y,hy,e⟩ := Finset.exists_mem_eq_sup' (s := window 0 n) ⟨0,by simp⟩
    (fun y => mean Λ n y + p*y)
  exact ⟨y,by simpa using hy,e⟩

theorem bestMean_add (Λ m n : ℕ) (p : ℝ) :
    bestMean Λ m p + bestMean Λ n p ≤ bestMean Λ (m+n) p := by
  obtain ⟨x,hx,ex⟩ := bestMean_attained Λ m p
  obtain ⟨y,hy,ey⟩ := bestMean_attained Λ n p
  have h : (x+y).natAbs ≤ m+n := (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx hy)
  refine le_trans ?_ (mean_le_best Λ p h)
  rw [Int.cast_add,ex,ey]
  linarith [mean_append Λ hx hy]

theorem tilt_error (Λ : ℕ) (z : Block n) (p : ℝ) :
    |tilt Λ z 0 p - bestMean Λ n p| ≤ maxError Λ z := by
  rw [abs_le]
  constructor
  · obtain ⟨x,hx,ex⟩ := bestMean_attained Λ n p
    have ht := gain_le_tilt Λ z p (x := 0) (y := x) (by simpa)
    simp only [Int.cast_zero,sub_zero] at ht
    linarith [(abs_le.mp (error_le Λ z x hx)).1]
  · obtain ⟨y,hy,ey⟩ := tilt_site Λ z 0 p
    simp only [Int.cast_zero,sub_zero] at ey hy
    linarith [(abs_le.mp (error_le Λ z y hy)).2,mean_le_best Λ p hy]

theorem bestMean_le (Λ n : ℕ) (p : ℝ) :
    bestMean Λ n p ≤ (1+|p|)*n := by
  obtain ⟨y,hy,ey⟩ := bestMean_attained Λ n p
  have h : |(y:ℝ)| ≤ n := by exact_mod_cast (show |y| ≤ n by rw [abs_le]; omega)
  have ha : p*y ≤ |p| * n := (le_abs_self (p*y)).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg p))
  rw [ey]
  linarith [(mean_bounds Λ n y).2]

theorem bestMean_limit (Λ : ℕ) (p : ℝ) :
    ∃ b : ℝ, Tendsto (fun n : ℕ => bestMean Λ n p / n) atTop (𝓝 b) ∧
      ∀ n : ℕ, 0 < n → bestMean Λ n p ≤ b*n := by
  have hs : Subadditive (fun n => -bestMean Λ n p) := by
    intro m n
    exact (neg_le_neg (bestMean_add Λ m n p)).trans_eq (neg_add _ _)
  have hb : BddBelow (Set.range fun n : ℕ => -bestMean Λ n p / n) := by
    refine ⟨-(1+|p|),?_⟩
    rintro _ ⟨n,rfl⟩
    rcases eq_or_ne n 0 with rfl|hn
    · simp only [Nat.cast_zero,div_zero]; exact neg_nonpos.mpr (by positivity)
    rw [le_div_iff₀ (by positivity),neg_mul,neg_le_neg_iff]
    exact bestMean_le Λ n p
  refine ⟨-hs.lim,by simpa only [neg_div,neg_neg] using (hs.tendsto_lim hb).neg,?_⟩
  intro n hn
  have hh := (le_div_iff₀ (by positivity)).mp (hs.lim_le_div hb hn.ne')
  rw [neg_mul]
  exact le_neg.mpr hh


theorem normalized_L1 {F : (n : ℕ) → Block n → ℝ} {a b : ℕ → ℝ}
    (hi : ∀ n, Integrable (F n) (law Λ n))
    (he : ∀ n z, |F n z - a n| ≤ maxError Λ z)
    (ha : Tendsto (fun n => a n / (n*(tau Λ:ℝ)) - b n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, |F n z / (n*(tau Λ:ℝ)) - b n| ∂law Λ n) atTop (𝓝 0) := by
  have h := ((maxError_sublinear Λ).div_const (tau Λ:ℝ)).add ha.abs
  simp only [zero_div,abs_zero,zero_add,div_div] at h
  refine squeeze_zero (fun n => integral_nonneg fun z => abs_nonneg _) (fun n => ?_) h
  let T := (n:ℝ)*(tau Λ:ℝ)
  have hp : 0 ≤ T := by unfold T; positivity
  have hb (z : Block n) : |F n z / T - b n| ≤ maxError Λ z / T + |a n / T - b n| := by
    apply le_trans (abs_sub_le _ (a n / T) _)
    rw [← sub_div,abs_div,abs_of_nonneg hp]
    exact add_le_add_left (div_le_div_of_nonneg_right (he n z) hp) _
  apply le_trans (integral_mono (((hi n).div_const T).sub (integrable_const (b n))).abs
    (((maxError_integrable Λ n).div_const T).add (integrable_const |a n / T - b n|)) hb)
  simp only [Pi.add_apply]
  rw [integral_add ((maxError_integrable Λ n).div_const T) (integrable_const _),
    integral_div,integral_const,probReal_univ,one_smul]

end
end KPZ.Penalty
