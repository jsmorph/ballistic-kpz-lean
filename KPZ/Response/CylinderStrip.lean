module

public import KPZ.Response.CylinderRampRates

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

open Calibration Fields Diameter
open Ramp (Prices)

variable {P : Prices} {B : Box} {a r b : History} {w f u g : List Move}
  {x : ℤ} {D Z T L d ε : ℝ} {S t : ℝ≥0} {n : ℕ}

structure Near (P : Prices) (r : History) (L : ℝ) (x : ℤ) (w : List Move) : Prop where
  path : Path r x w
  high : ∃ p, P.pay x (endpoint x w) p ∧ P.maximum r ≤ p + score w + L

theorem Near.mono (h : Near P r L x w) (hl : L ≤ T) : Near P r T x w := by
  obtain ⟨p,hp,he⟩ := h.high
  exact ⟨h.path,p,hp,he.trans (add_le_add le_rfl hl)⟩

theorem Near.sub (h : Near P (a++r++b) L x (f++u++g)) (hf : Path a x f)
    (hu : Path r (endpoint x f) u) (hg : Path b (endpoint (endpoint x f) u) g) :
    Near (P.sub a b) r L (endpoint x f) u := by
  obtain ⟨p,hp,he⟩ := h.high
  rw [endpoint_append,endpoint_append] at hp
  refine ⟨hu,p + score f + score g,⟨x,f,g,p,hp,hf,rfl,hg,rfl⟩,?_⟩
  rw [Prices.maximum_sub]
  simp only [score_append,Nat.cast_add] at he
  linarith only [he]

def strip (P : Prices) (B : Box) (Z L : ℝ) (z : ℤ) (R : ℕ) : Set History :=
  {r | (∃ x w, Near P r L x w ∧ inside (window z R) x w ∧ Z ≤ score w) ∧
    ∃ y v, Near P r L y v ∧ inside (B \ window z (2*R)) y v}

private theorem strip_bound (h : S = n*t) (hz : speed*S - n*beta t ≤ Z) (hl : L ≤ beta t/2)
    (P : Prices) (B : Box) (z : ℤ) (R : ℕ) :
    (historyLaw B S).real (strip P B Z L z R) ≤
      (Ramp.law B t n).real (P.separated B t n z R) := by
  have hf := joined_law B t n
  rw [← h] at hf
  rw [← hf.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  refine measureReal_mono ?_
  rintro r ⟨⟨x,w,hw,hi,hs⟩,y,v,hv,hj⟩
  refine ⟨⟨x,w,⟨hw.path,(hw.mono hl).high⟩,hi,le_trans ?_ (hz.trans hs)⟩,
    y,v,⟨hv.path,(hv.mono hl).high⟩,hj⟩
  rw [h,NNReal.coe_mul,NNReal.coe_natCast]
  exact le_of_eq (by ring)

/-- The two strips estimate, uniformly over all sufficiently long
durations, spatial translates and bounded exterior prices. -/
theorem strip_probability (hd : 0 < d) (hD : 1 ≤ D) (he : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ S : ℝ≥0 in atTop, ∀ R : ℕ, d*spatialWidth S ≤ R →
    R ≤ 2*span D S → ∀ z : ℤ, ∀ B : Box, window z (2*R) ⊆ B →
    ∀ P : Prices, ∀ L : ℝ, L ≤ σ*beta S → ∀ Z : ℝ, speed*S-D*beta S ≤ Z →
      (historyLaw B S).real (strip P B Z L z R) ≤ ε := by
  have hk := local_of_growth angular_contraction Centered.tail beta_growth (by norm_num : (0.99:ℝ)<1)
  obtain ⟨K,hK,h⟩ := Ramp.priced_grid_paths beta_growth hk
  obtain ⟨p,L,hp,ha⟩ := Force.available angular_contraction beta_growth hk hK
  obtain ⟨n,hn,hb⟩ := ((eventually_gt_atTop 0).and (panel_sizes hd hD hp he L)).exists
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨1/(2*n),by positivity,?_⟩
  have ht : Tendsto (fun S : ℝ≥0 => S / n) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  filter_upwards [ht.eventually h,ht.eventually ha,ht.eventually hb]
    with S hs ha hb R hr hR z B hB P A hA Z hZ
  have hS : S = n*(S/n) := (mul_div_cancel₀ _ (by positivity)).symm
  obtain ⟨hz,he⟩ := hb S hS
  obtain ⟨h₁,h₂⟩ := he R hr hR
  apply le_trans (strip_bound hS (le_trans (sub_le_sub_left hz _) hZ) ?_ P B z R)
  · exact (hs hp hn h₁ hB ha P).trans (h₂ z)
  apply hA.trans
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hz,le_mul_of_one_le_left (beta_pos S).le hD]

end Cylinder

end Coordinates

end Response

end
end KPZ
