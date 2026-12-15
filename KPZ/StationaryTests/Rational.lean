module

public import KPZ.StationaryTests.Continuity

@[expose] public section

namespace KPZ.StationaryTests

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Equilibrium Profiles Calibration Interpolation KPZDirectedLandscape
open Mixing (phase size)
open StationaryLimit (interval)
open Response (NormBound)
open scoped Intrinsic
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {σ : LineLaw} {m κ : ℕ → ℕ}
  {A W : Curve} {ν : FieldLaw} {ι : Type} {a b d : ℝ} {V : ℝ≥0}

private theorem below_exists (x : ℝ) (n : ℕ) :
    ∃ q : ℚ, x - ((n:ℝ)+1)⁻¹ < q ∧ (q:ℝ) < x :=
  exists_rat_btwn (sub_lt_self _ (by positivity))

private def lo (x : ℝ) (n : ℕ) : ℚ := (below_exists x n).choose

private def hi (x : ℝ) (n : ℕ) : ℚ := -lo (-x) n

private theorem lower (x : ℝ) (n : ℕ) : (lo x n:ℝ) < x :=
  (below_exists x n).choose_spec.2

private theorem higher (x : ℝ) (n : ℕ) : x < (hi x n:ℝ) := by
  simpa only [hi,Rat.cast_neg,neg_neg] using neg_lt_neg (lower (-x) n)

private theorem lo_limit (x : ℝ) : Tendsto (fun n => (lo x n:ℝ)) atTop (𝓝 x) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simp only [one_div] at h
  have ht := (tendsto_const_nhds (x := x)).sub h
  rw [sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => (below_exists x n).choose_spec.1.le) (fun n => (lower x n).le)

private theorem hi_limit (x : ℝ) : Tendsto (fun n => (hi x n:ℝ)) atTop (𝓝 x) := by
  simpa only [hi,Rat.cast_neg,neg_neg] using (lo_limit (-x)).neg

private theorem weight_limit (hd : 0 < d) (x : ℝ) :
    Tendsto (fun n => (lo (x*d) n:ℝ) * d⁻¹) atTop (𝓝 x) := by
  simpa only [mul_inv_cancel_right₀ hd.ne'] using (lo_limit (x*d)).mul_const d⁻¹

theorem SepTest.separated (h : SepTest ρ) (hρ : StationarySlopes ρ) (hs : Converges ρ κ A W σ ν) :
    Separated σ := by
  intro ι _ l r θ hx hp
  let L (n : ℕ) (i : ι) := hi (l i) n
  let R (n : ℕ) (i : ι) := lo (r i) n
  let Θ (n : ℕ) (i : ι) := lo (θ i * size σ 1) n
  have ht := split_limit σ (L := fun n i => L n i) (R := fun n i => R n i)
    (Θ := fun n i => Θ n i * (size σ 1)⁻¹) (l := l) (r := r) (θ := θ)
    (fun i => hi_limit _) (fun i => lo_limit _)
    (fun i => weight_limit ((Mixing.regular hρ hs).positive zero_lt_one) _)
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  have hv : ∀ᶠ n in atTop, ∀ i, L n i ≤ R n i := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(hi_limit _).eventually_lt (lo_limit _) (hx i)]
      with n hn
    exact_mod_cast hn.le
  filter_upwards [hv] with n hn
  refine (h.limit hρ hs (L n) (R n) (Θ n) hn ?_).symm
  intro i j hij
  have hsep {i j} (he : r i ≤ l j) : R n i < L n j := by
    exact_mod_cast ((lower _ n).trans_le he).trans (higher _ n)
  exact (hp hij).imp hsep hsep

variable [Fintype ι]

private theorem ordered (h : MeanTest ρ) (hρ : StationarySlopes ρ) (hs : Converges ρ κ A W σ ν)
    [Nonempty ι] {a b : ℚ} (hab : a < b) (l r θ : ι → ℚ) (he : ∀ i, l i < a ∧ r i < a) :
    cross σ a b (fun i => l i) (fun i => r i) (fun i => θ i * (size σ 1)⁻¹) = 0 := by
  let L := fun i => min (l i) (r i)
  let R := fun i => max (l i) (r i)
  let Θ := fun i => if l i ≤ r i then θ i else -θ i
  have hu := h.limit hρ hs hab L R Θ (fun i =>
    ⟨min_le_max,max_lt (he i).1 (he i).2⟩)
  refine Eq.trans ?_ hu
  apply integral_congr_ae
  apply ae_of_all
  intro f
  refine congrArg (fun z => phase z * (Mixing.gap a b f : ℂ)) ?_
  apply Finset.sum_congr rfl
  intro i _
  rcases le_or_gt (l i) (r i) with hl|hl
  · simp only [L,R,Θ,min_eq_left hl,max_eq_right hl,ite_eq_left hl]
  simp only [L,R,Θ,min_eq_right hl.le,max_eq_left hl.le,ite_eq_right hl.not_ge,
    Rat.cast_neg,Mixing.gap]
  ring

theorem MeanTest.continuous (h : MeanTest ρ) (hρ : StationarySlopes ρ)
    (hs : Converges ρ κ A W σ ν) : Mixing.MeanTest σ := by
  intro a b hab ι _ l r θ hx
  change cross σ a b l r θ = 0
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    simp only [cross,Finset.univ_eq_empty,Finset.sum_empty,Mixing.phase_zero,one_mul,
      integral_complex_ofReal,(Mixing.regular hρ hs).mean_gap,Complex.ofReal_zero]
  | inr hi' =>
    let L (n : ℕ) (i : ι) := lo (l i) n
    let R (n : ℕ) (i : ι) := lo (r i) n
    let Θ (n : ℕ) (i : ι) := lo (θ i * size σ 1) n
    have ht := cross_limit hρ hs (hi_limit a) (hi_limit b)
      (L := fun n i => L n i) (R := fun n i => R n i)
      (Θ := fun n i => Θ n i * (size σ 1)⁻¹) (l := l) (r := r) (θ := θ)
      (fun i => lo_limit _) (fun i => lo_limit _)
      (fun i => weight_limit ((Mixing.regular hρ hs).positive zero_lt_one) _)
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [(hi_limit a).eventually_lt (hi_limit b) hab]
      with n hn
    have hle {x : ℝ} (he : x ≤ a) : lo x n < hi a n := by
      exact_mod_cast ((lower _ n).trans_le he).trans (higher _ n)
    exact (ordered h hρ hs (a := hi a n) (b := hi b n) (by exact_mod_cast hn)
      (L n) (R n) (Θ n) (fun i => ⟨hle (hx i).1,hle (hx i).2⟩)).symm

end
end KPZ.StationaryTests
