module

public import KPZ.RoadLower.Arches
public import KPZ.RoadLower.PanelEstimate
public import KPZ.Road.Floor

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open Penalty Road Barrier ProbabilityTheory
open scoped Witness Classical

variable {Λ k m n r R M i j t : ℕ} {f : Frame} {ω : Inputs}
  {ρ W E a b C p s u α κ δ L : ℝ}

def middle (f : Frame) := 100*(f.layers:ℤ)
def centers (f : Frame) := KPZ.window (100*f.drift) (7*f.drift.natAbs/4)
def tube (f : Frame) := KPZ.window (100*f.drift) (2*f.drift.natAbs)

theorem full_scale (hΛ : 0 < Λ) (hs : Parameters s M) (ha : Admissible M n u)
    (hf : 1000/s ≤ n*u) :
    Scale (frame Λ s n u) n (frame Λ s n u).layers :=
  { frame_scale hΛ hs ha hf with duration := le_rfl }

theorem ridge_mean (hf : Scale f n f.layers) (d : Rule f) (Λ : ℕ) :
    (∫ ω, d.ridge.charge Λ (middle f) f.layers ω ∂inputs Λ) = d.mean Λ := by
  have he : d.ridge.charge Λ (middle f) f.layers = (d.atPoint 0).charge Λ (middle f) f.layers := by
    funext ω
    exact travel_congr (fun _ hi hj => hf.ridge_eq d ω hi hj) Λ ω.1
  rw [he]
  simp only [Rule.atPoint_charge]
  rw [integral_preserving (shift_law Λ 0) (d.charge_regular _ _ _).1,d.integral_period]

theorem centers_card (hf : Scale f n f.layers) :
    (f.drift:ℝ) ≤ (centers f).card ∧ ((centers f).card:ℝ) ≤ 5*f.drift := by
  unfold centers
  rw [window_card]
  have := hf.drift
  constructor
  · simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr
      (show f.drift ≤ (↑(2*(7*f.drift.natAbs/4)+1:ℕ):ℤ) by omega)
  simpa only [Int.cast_natCast,Int.cast_mul,Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr
    (show (↑(2*(7*f.drift.natAbs/4)+1:ℕ):ℤ) ≤ 5*f.drift by omega)

theorem centers_in_tube (hf : Scale f n f.layers) (hr : (4:ℝ)*R ≤ f.drift) :
    ∀ z ∈ centers f, KPZ.window z R ⊆ tube f := by
  intro z hz x hx
  have h : (4:ℤ)*R ≤ f.drift := by exact_mod_cast hr
  unfold centers at hz
  unfold tube
  rw [mem_window] at hz hx ⊢
  have := hf.drift
  omega

theorem ridge_centers (hf : Scale f n f.layers) (hr : (4:ℝ)*r ≤ f.drift)
    (hb : 2*f.radius ≤ f.drift) (hk : k*m ≤ f.layers) (d : Rule f)
    (ω : Inputs) (i : ℕ) (hi : i < k) :
    KPZ.window (d.ridge.site ω (time (middle f) m i)) r ⊆ centers f := by
  let t := time (middle f) m i
  have h₁ : 100*(f.layers:ℤ) ≤ t := by unfold t time middle; omega
  have h₂ : t ≤ 100*(f.layers:ℤ)+f.layers :=
    add_le_add_right (Int.ofNat_le.mpr ((Nat.mul_le_mul_right m hi.le).trans hk)) _
  have ht := hf.central h₁ h₂
  have hu := abs_le.mp (hf.ridge_tracks d ω h₁ h₂)
  have ha : |(d.ridge.site ω t:ℝ)-100*f.drift| + r ≤ (7:ℝ)*f.drift/4 := by
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith only [ht,hu,hb,hr,hf.drift_real]
  apply small_window
  have hv : (↑((d.ridge.site ω t-100*f.drift).natAbs+r:ℕ):ℝ) ≤
      (7:ℝ)*f.drift/4 := by simpa using ha
  have h₃ : ((d.ridge.site ω t-100*f.drift).natAbs+r:ℕ) ≤ 7*f.drift.natAbs/4 := by
    have h₄ : (↑((d.ridge.site ω t-100*f.drift).natAbs+r:ℕ):ℤ)*4 ≤ 7*f.drift :=
      (Int.cast_le (R := ℝ)).mp (by
        simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using
          (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mp hv)
    omega
  simpa using (Nat.cast_le (α := ℝ)).mpr h₃

theorem ridge_range (hf : Scale f n f.layers) (d : Rule f)
    (ω : Inputs) (j : ℤ) (hi : middle f ≤ j) (hi' : j ≤ middle f+f.layers) :
    |(d.ridge.site ω j:ℝ)| ≤ 102*f.drift := by
  have ht := hf.central hi hi'
  have hu := abs_le.mp (hf.ridge_tracks d ω hi hi')
  rw [abs_le]
  constructor <;> linarith only [ht,hu,hf.radius,hf.drift_real]

theorem ridge_confined (hf : Scale f n f.layers) (d : Rule f)
    (ω : Inputs) (j : ℤ) (hi : middle f ≤ j) (hi' : j < middle f+f.layers) :
    d.ridge.site ω j ∈ KPZ.window 0 (200*n) := by
  have hx := ridge_range hf d ω j hi hi'.le
  have hn : (f.drift:ℝ) ≤ n := by
    have h₁ := (Nat.cast_le (α := ℝ)).mpr hf.steps
    simpa [abs_of_pos hf.drift_real] using h₁
  apply mem_window.mpr
  apply (Nat.cast_le (α := ℝ)).mp
  simp
  linarith only [hx,hn,hf.drift_real]

theorem ridge_budget (hf : Scale f n f.layers) (hb : 2*f.radius ≤ f.drift)
    (d : Rule f) (hk : k*m ≤ f.layers) (hr : (4:ℝ)*r ≤ f.drift)
    (H : Arches Λ m k r R (centers f) (tube f) ρ W E p a C)
    (hgood : ManyGood Λ m k d.ridge (middle f) W E) :
    fraction a C p * E / ρ ≤ 2412 * d.mean Λ := by
  have he : ∀ p ∈ strip (tube f) (middle f) (k*m), d.valley.Avoids p := by
    intro p hp
    exact hf.valley_avoids d (strip_subset (Finset.Subset.refl (tube f)) le_rfl
      (add_le_add_right (Int.ofNat_le.mpr hk) (middle f)) hp)
  have hx := H.budget hgood (ridge_centers hf hr hb hk d) he (hf.first d) (hf.last d)
    (by unfold middle; omega) (by unfold middle; omega)
  refine hx.trans ?_
  have h₁ := d.ridge_budget H.positive (-(f.layers:ℤ)) 402
  have h₂ := d.valley_budget H.positive (-(f.layers:ℤ)) 402
  norm_num at h₁ h₂
  linarith only [h₁,h₂]

end
end KPZ.RoadLower
