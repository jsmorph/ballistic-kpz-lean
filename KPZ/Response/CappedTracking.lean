module

public import KPZ.Response.CappedLevels
public import KPZ.Response.FreshEstimate

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Cylinder

open Exposure
open scoped ENNReal

open Calibration Marks Harris

variable {n : ℕ} {B : Box} {X Y : Set (Fin n → ℤ)} {R H : ℝ}
  {S : Finset (Fin n)} {t : ℝ≥0}

def Thin (X : Set (Fin n → ℤ)) (S : Finset (Fin n)) (R : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ i ∈ S, |(x i:ℝ) - y i| ≤ R

theorem Thin.mono (h : Thin Y S R) (h' : X ⊆ Y) : Thin X S R :=
  fun x hx y hy => h x (h' hx) y (h' hy)

open scoped Classical in
def nearby (B : Box) (X : Set (Fin n → ℤ)) (R : ℝ) (i : Fin n) : Box :=
  B.filter fun z => ∃ x ∈ X, |(x i:ℝ) - z| ≤ R

open scoped Classical in
theorem mem_nearby {i : Fin n} {z : ℤ} :
    z ∈ nearby B X R i ↔ z ∈ B ∧ ∃ x ∈ X, |(x i:ℝ) - z| ≤ R :=
  Finset.mem_filter

theorem Thin.narrow (h : Thin X S R) {D : ℝ} (hd : 3*R ≤ D) (i : Fin n) (hi : i ∈ S) :
    Narrow (nearby B X R i) D := by
  intro a ha b hb
  obtain ⟨_,x,hx,h₁⟩ := mem_nearby.mp ha
  obtain ⟨_,y,hy,h₂⟩ := mem_nearby.mp hb
  rw [abs_sub_comm] at h₁
  exact (abs_sub_le (a:ℝ) (x i) b).trans
    ((add_le_add h₁ ((abs_sub_le (x i:ℝ) (y i) b).trans
      (add_le_add (h x hx y hy i hi) h₂))).trans (by linarith only [hd]))

def Tracks (B : Box) (X : Set (Fin n → ℤ)) (S : Finset (Fin n)) (R H : ℝ)
    (t : ℝ≥0) (s : Sequence n) : Prop :=
  -H ≤ ∑ i ∈ S, ((highest (nearby B X R i) (s i):ℝ) - speed*t)

theorem Tracks.mono {r s : Sequence n} (h : Tracks B X S R H t r)
    (h' : X ⊆ Y) (hrs : Grows r s) : Tracks B Y S R H t s := by
  refine h.trans (Finset.sum_le_sum fun i _ => sub_le_sub_right ?_ _)
  apply Nat.cast_le.mpr
  refine (highest_mono _ (hrs i)).trans (Finset.sup_le ?_)
  intro z hz
  obtain ⟨hb,x,hx,h₁⟩ := mem_nearby.mp hz
  exact Finset.le_sup (mem_nearby.mpr ⟨hb,x,h' hx,h₁⟩)

theorem tracking_probability (A : Box) {d q c : ℝ} (hf : Fresh d q c t)
    (hq : 0 < q) (h : Thin X S R) (hd : 3*R ≤ d * spatialWidth t) :
    panelLaw A (fun _ => t) {s | Tracks B X S R H t s} ≤
      ENNReal.ofReal (exp (q / beta t * H - S.card*c)) := by
  let z := q / beta t
  have hz : 0 ≤ z := (div_pos hq (beta_pos t)).le
  let J := nearby B X R
  have h₁ (i) (hi : i ∈ S) :=
    (finite_le_panel A (J i) t hz).trans (hf _ (h.narrow hd i hi))
  apply le_trans _ (fresh_weight A (fun _ => t) J S (z*H) c h₁)
  rw [← lintegral_indicator_one (show MeasurableSet {s | Tracks B X S R H t s} from .of_discrete)]
  refine lintegral_mono fun r => ?_
  by_cases hr : Tracks B X S R H t r
  · rw [Set.indicator_of_mem hr]
    have hg := mul_le_mul_of_nonneg_left hr hz
    rw [Finset.mul_sum,mul_neg] at hg
    have he := ENNReal.ofReal_le_ofReal (one_le_exp (neg_le_iff_add_nonneg'.mp hg))
    rw [ENNReal.ofReal_one,exp_add,ENNReal.ofReal_mul (exp_pos _).le,exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)] at he
    exact he
  rw [Set.indicator_of_notMem hr]
  exact zero_le

end Cylinder

end Coordinates

end Response

end
end KPZ
