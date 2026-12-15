module

public import KPZ.Comparison.Endpoint.Motion

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}
  {h v S T' : ℝ≥0} {a' R : ℝ} {x' : ℤ} {ρ : Timeline}

def Perturb (b : Bool) (a : ℝ) (T : ℝ≥0) (x : ℤ) (a' : ℝ) (T' : ℝ≥0) (x' z : ℤ)
    (E : ℝ) (ρ : Timeline) :=
  cost b T' (piece b a' T' ρ) x' z ≤ cost b T (piece b a T ρ) x z + E

theorem shorter_width (hv : 0 < v) (ht : t ≤ 2*v) :
    spatialWidth t ≤ 2*spatialWidth v := by
  have h₂ := angularWidth_antitone hv (show v ≤ 2*v by simp [two_mul])
  rcases eq_or_ne t 0 with rfl|h
  · simpa [spatialWidth] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (spatialWidth_pos hv).le
  apply (spatialWidth_mono (pos_of_ne_zero h) ht).trans
  unfold spatialWidth
  rw [NNReal.coe_mul,NNReal.coe_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ v.coe_nonneg) zero_le_two

theorem exchange_end (h₁ : Via b a T t x y z 0 ρ)
    (hh : Motion b a T t x z R ρ) (hR : 1 ≤ R)
    (h₂ : ∀ w : ℤ, |(w:ℝ)-x'| ≤ (2*R+1)*spatialWidth v →
      reaches b (piece b a' v ρ) x' w ∧ cost b v (piece b a' v ρ) x' w ≤ E)
    (he : a+t = a'+v) (hd : T' = v+(T-t))
    (hp : Pasting b (piece b a' v ρ) (piece b (a'+v) (T-t) ρ) (piece b a' T' ρ))
    (hh₀ : 0 < h) (hv : h ≤ v) (ht : t ≤ 2*v) (hx : |(x:ℝ)-x'| ≤ spatialWidth h) :
    Perturb b a T x a' T' x' z (E + R*beta t) ρ := by
  obtain ⟨hy,hy'⟩ := hh y (h₁.mono (beta_pos _).le)
  have hz : |(y:ℝ)-x'| ≤ (2*R+1)*spatialWidth v := by
    have hw := shorter_width (hh₀.trans_le hv) ht
    linarith only [hy,hx,mul_le_mul_of_nonneg_left hw (zero_le_one.trans hR),
      spatialWidth_mono hh₀ hv,abs_sub_le (y:ℝ) x x']
  obtain ⟨hr,hk⟩ := h₂ y hz
  have hl := h₁.last
  have hm := h₁.bound
  rw [he] at hl hm
  have hu := (hp.combine hr hl hd).2
  unfold Perturb
  linarith only [hu,hm,hk,(abs_le.mp hy').1]

def Inside (b : Bool) (t : ℝ≥0) (x : ℤ) (R E : ℝ) (ω : Slice) :=
  ∀ y : ℤ, |(y:ℝ)-x| ≤ R*spatialWidth t →
    reaches b ω x y ∧ cost b t ω x y ≤ E

theorem inside (h : Except (clocks t) G (BoundedBox b t D E)) (ht : 0 < t)
    (x : ℤ) (hR : R ≤ D) :
    Except (clocks t) G (Inside b t x R E) := by
  apply (h.pull (fromSiteAt_law x t)).imp
  intro ω hh y hy
  have hy' := hy.trans (mul_le_mul_of_nonneg_right hR (spatialWidth_pos ht).le)
  obtain ⟨h₁,h₂⟩ := hh 0 (y-x) (by simpa using (abs_nonneg _).trans hy') (by simpa)
  rw [cost_shift,zero_add,sub_add_cancel] at h₂
  rw [reaches_shift,zero_add,sub_add_cancel] at h₁
  exact ⟨h₁,(le_abs_self _).trans h₂⟩

theorem perturb_long (h₁ : Except process G (Motion b a T t x z R))
    (h₂ : Except (clocks v) F (Inside b v x' (2*R+1) E))
    (h₃ : Except (clocks T) H (Inside b T x D P))
    (hR : 1 ≤ R) (he : a+t = a'+v) (hd : T' = v+(T-t))
    (hh₀ : 0 < h) (hv : h ≤ v) (ht : t ≤ 2*v) (ht' : t ≤ T)
    (hx : |(x:ℝ)-x'| ≤ spatialWidth h) (hz : |(z:ℝ)-x| ≤ D*spatialWidth T) :
    Except process (G+F+H) (Perturb b a T x a' T' x' z (E+R*beta t)) := by
  apply ((h₁.and (h₂.pull (piece_law b a' v))).and (h₃.pull (piece_law b a T))).eventually
  filter_upwards [split_exists b a ht',split_time b a' hd] with ρ hs hp
  rintro ⟨⟨hm,hh⟩,hu⟩
  obtain ⟨y,hy⟩ := hs _ _ (hu _ hz).1
  exact exchange_end hy hm hR hh he hd hp hh₀ hv ht hx

end
end KPZ.Comparison.Endpoint
