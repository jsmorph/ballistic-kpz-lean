module

public import KPZ.ReferenceShape.Scale

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}
open ReferenceSpatial ReferenceCompact

variable {l : ℤ} {D R : ℝ} {w : State}
open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics

variable {τ : Time} {Q : FieldLaw} {γ : ProbabilityMeasure Realization} {n : ℕ}

theorem band_eventually (τ : Time) (hr : 1 ≤ R) (hu : 1 ≤ u)
    (hy : |y| < R*canonicalWidth τ) :
    ∀ᶠ n : ℕ in atTop, Band (canonicalHeight τ*n) R u (layers τ n) (terminal τ y n) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (canonicalHeight_pos τ)
  filter_upwards [ht.eventually_ge_atTop (8192*u),ht.eventually_ge_atTop (32*R^2),
    room_for_time τ,(site_limit y).abs.eventually_lt_const hy,eventually_gt_atTop 0]
    with n hn hm hd hi h₀
  refine ⟨hu,hn,hr,hm,hd.1,hd.2,?_⟩
  simp only [terminal,layers,Int.cast_add,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat]
  rw [show (half τ.val n:ℝ)+site y n - 2*half τ.val n/2 = site y n by ring,
    mul_pow,← canonicalWidth_sq,← mul_assoc]
  simpa only [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),
    div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)] using hi.le

theorem width_eventually (τ : Time) (y : ℝ) :
    ∀ᶠ n : ℕ in atTop, (terminal τ (y+canonicalWidth τ) n:ℝ) - terminal τ y n ≤
      2*(canonicalHeight τ*n)^2 := by
  have ht := (site_limit (y+canonicalWidth τ)).sub (site_limit y)
  have he : y+canonicalWidth τ-y < 2*canonicalWidth τ := by linarith [canonicalWidth_pos τ]
  filter_upwards [ht.eventually_lt_const he,eventually_gt_atTop 0] with n hn h₀
  rw [← sub_div,div_lt_iff₀ (by positivity)] at hn
  simp only [terminal,Int.cast_add,Int.cast_natCast,add_sub_add_left_eq_sub,mul_pow,
    ← canonicalWidth_sq,← mul_assoc]
  exact hn.le

theorem terminal_mono (τ : Time) (n : ℕ) : Monotone (fun y => terminal τ y n) := by
  intro a b h
  exact add_le_add le_rfl (Int.floor_mono (mul_le_mul_of_nonneg_right h (sq_nonneg _)))

def slack (u R : ℝ) := 15000000*u^2 + 64*R

theorem fixed_interval (τ : Time) (hu : 1 ≤ u) (y : ℝ) (hr : 1 ≤ R)
    (hy : |y| < R*canonicalWidth τ) (hy' : |y+canonicalWidth τ| < R*canonicalWidth τ) :
    ∀ᶠ n : ℕ in atTop, Except Reference.field (36*exp (-u)) (fun z =>
      ∀ t ∈ Icc y (y+canonicalWidth τ),
        |Reference.kernel τ.val t n z 0 + charge τ y n| ≤ slack u R*canonicalHeight τ) := by
  filter_upwards [band_eventually τ hr hu hy,band_eventually τ hr hu hy',width_eventually τ y,
    eventually_gt_atTop 0] with n ha hb hw hn
  refine (ha.interval hb hw).imp fun z hz t ht => ?_
  specialize hz (terminal τ t n) ⟨terminal_mono τ n ht.1,terminal_mono τ n ht.2⟩
  change |Reference.point z 0 (layers τ n) (terminal τ t n)/(2*n) +
    quadratic (layers τ n) (terminal τ y n)/(2*n)| ≤ _
  rw [← add_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*n),div_le_iff₀ (by positivity)]
  exact hz.trans_eq (by unfold slack; ring)

end
end KPZ.ReferenceShape
