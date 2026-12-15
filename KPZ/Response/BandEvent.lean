module

public import KPZ.Response.BandPanel
public import KPZ.Response.FreeSegment

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

open Calibration Fields Comparison.Endpoint Comparison.Shape

variable {s : ℝ≥0} {L r A : ℝ} {j x : ℤ} {w : List Move}

theorem close_column (hL : 1 ≤ L) (h : bin L x = j) :
    |(x:ℝ) - ⌊(j:ℝ)*L⌋| ≤ 2*L := by
  have hb := bin_bounds (zero_lt_one.trans_le hL) x
  rw [h] at hb
  exact abs_le.mpr ⟨by linarith [Int.floor_le ((j:ℝ)*L)],
    by linarith [Int.lt_floor_add_one ((j:ℝ)*L)]⟩

theorem events_bound :
    ∃ C p K : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ 1 ≤ K ∧ ∀ r : ℝ, 1 ≤ r →
      ∀ R : ℕ, K*r^p ≤ R → ∀ s : ℝ≥0, 1 ≤ s → 1 ≤ spatialWidth s →
      ∀ S : Set ℝ, S.Countable → ∀ u i j,
        law.real (events S u s (2*C*r^p*beta s) (spatialWidth s) R i j) ≤ C*exp (-r) := by
  obtain ⟨C,p,hC,hp,h⟩ := panel_bound (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨L,hL,hl⟩ := cone_half.distance Range.estimates.window
  let K := L*(1+26*C)
  have hL' := zero_lt_one.trans_le hL
  have hC' := zero_lt_one.trans_le hC
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hL (by linarith)
  refine ⟨C,p,K,hC,hp,hK,?_⟩
  intro r hr R hR s hs hw S hS u i j
  let c := ⌊(j:ℝ)*spatialWidth s⌋
  apply le_trans _ (h S hS s hs r hr (row u s i) c)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro y ⟨a,ha,b,hb,hu,hab,ht,x,B,w,hx,hp',hg,he⟩ hy
  have ht' : b ≤ row u s i + s := by simpa [row,add_mul,add_assoc] using ht
  have hv := hy a ha b hb hu hab ht' x (close_column hw hx) B w hp'
  have hh : 0 ≤ bill (1/2) s (disp w) := cone_half.bill_nonneg s.coe_nonneg _
  have hβ := beta_pos s
  have hr' := zero_lt_one.trans_le hr
  rcases hg with hg|hg
  · linarith only [hg,hv,hh,show 0 < C*r^p*beta s by positivity]
  have hf : bill (1/2) s (disp w) / beta s < 26*C*r^p :=
    (div_lt_iff₀ hβ).mpr (by linarith only [he,hv])
  have h₁ := (hl s hs (disp w)).trans_lt
    (mul_lt_mul_of_pos_left (add_lt_add_right hf _) hL')
  have h₂ : L*(1+26*C*r^p) ≤ K*r^p := by
    unfold K
    linarith only [mul_le_mul_of_nonneg_left (one_le_rpow hr (zero_le_one.trans hp)) hL'.le]
  exact (h₁.trans_le (h₂.trans hR)).not_ge
    ((le_div_iff₀ (zero_lt_one.trans_le hw)).mpr hg)

theorem high_bound {D : ℝ} (hD : 0 ≤ D) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ s : ℝ≥0, 1 ≤ s → ∀ r : ℝ, 1 ≤ r →
      ∀ (u t : ℝ), u ≤ t → t ≤ u+s → ∀ (c : ℤ) (R : ℕ), R ≤ D*spatialWidth s →
        law.real (high u t (window c R) (2*C*r^p*beta s)) ≤ C*exp (-r) := by
  obtain ⟨C,p,hC,hp,h⟩ := panel_bound hD
  refine ⟨C,p,hC,hp,?_⟩
  intro s hs r hr u t hu ht c R hR
  let S := Set.range (fun a : ℚ => project u t a)
  have hS : S.Countable := Set.countable_range _
  let F := panel S u s c D (C*r^p*beta s)
  have he : high u t (window c R) (2*C*r^p*beta s) ≤ᵐ[law] {y | ¬ F y} := by
    filter_upwards [mesh_ae hS] with y hy hy' hf
    have hr' := zero_lt_one.trans_le hr
    have hC' := zero_lt_one.trans_le hC
    have hβ := beta_pos s
    have h₀ : 0 < C*r^p*beta s := by positivity
    obtain ⟨a,b,hab,x,w,hw,hx,_,hg⟩ := high_iff.mp hy' (3/2*C*r^p*beta s) (by linarith)
    have ha : project u t a ∈ S := ⟨a,rfl⟩
    have hb : project u t b ∈ S := ⟨b,rfl⟩
    change Path (read y (project u t a) (project u t b) (window c R)) x w at hw
    rcases hab.eq_or_lt with hEq|hab
    · rw [hEq,hy.empty (subset_cuts _ hb)] at hw
      cases hw
      rw [hEq,score,Nat.cast_zero] at hg
      linarith
    have hx' : |(x:ℝ)-c| ≤ D*spatialWidth s := by
      have hh : ((x-c).natAbs:ℝ) ≤ R := Nat.cast_le.mpr (mem_window.mp hx)
      exact (by simpa using hh : |(x:ℝ)-c| ≤ R).trans hR
    have he := hf _ ha _ hb (le_max_left _ _) hab ((max_le hu (min_le_left _ _)).trans ht)
      x hx' _ w hw
    unfold earned at he
    linarith only [he,hg,h₀,cone_half.bill_nonneg s.coe_nonneg (disp w)]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)).trans
    (h S hS s hs r hr u c)

end Band

end Coordinates

end Response

end
end KPZ
