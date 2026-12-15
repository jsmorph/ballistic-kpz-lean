module

public import KPZ.RoadLower.Tube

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

structure Layout (f : Frame) (Λ n j k : ℕ) (u : ℝ) : Prop where
  scale : Scale f n f.layers
  radius : 2*f.radius ≤ f.drift
  above : (f.drift:ℝ) ≤ n*u
  below : n*u ≤ 2*f.drift
  positive : 1 ≤ k
  length : ∃ r : ℕ, r ≤ Dyad.duration j ∧ f.layers = k*layersAt j Λ+r*Λ^10
  lower : (n:ℝ) ≤ 2*k*2^j
  upper : k*(2:ℝ)^j ≤ 2*n

theorem layout (hΛ : 0 < Λ) (hs : Parameters s M) (ha : Admissible M n u)
    (hf : 1000/s ≤ n*u) (hn : Dyad.duration j ≤ n) :
    ∃ k : ℕ, Layout (frame Λ s n u) Λ n j k u := by
  obtain ⟨l,hl⟩ := hs.divisible ha.time
  obtain ⟨_,hb,hb',hc⟩ := frame_scales Λ hs ha hf
  let d := Dyad.duration j
  have hd := Dyad.duration_pos j
  let k := (n+l)/d
  let r := (n+l)%d
  have hr : r ≤ d := (Nat.mod_lt _ hd).le
  have hk : 1 ≤ k := (Nat.one_le_div_iff hd).mpr (hn.trans (Nat.le_add_right _ _))
  have h₁ : n+l=k*d+r := by rw [Nat.mul_comm k]; exact (Nat.div_add_mod (n+l) d).symm
  have h₂ : (n:ℝ)+l = k*(2:ℝ)^j+r := by
    simpa [d] using congrArg (Nat.cast : ℕ → ℝ) h₁
  have h₃ : (r:ℝ) ≤ k*(2:ℝ)^j := by
    have h := hr.trans (Nat.le_mul_of_pos_left d hk)
    simpa [d] using (Nat.cast_le (α := ℝ)).mpr h
  refine ⟨k,full_scale hΛ hs ha hf,hb,hc,?_,hk,⟨r,hr,?_⟩,?_,?_⟩
  · change n*u/2 ≤ _ at hb'
    linarith only [hb']
  · rw [← Nat.cast_inj (R := ℝ),frame_layers Λ hs ha]
    unfold layersAt
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,cast_duration]
    linarith only [congrArg (fun y => y*(Λ:ℝ)^10) h₂,
      congrArg (fun y => y*(Λ:ℝ)^10) hl]
  · linarith only [h₂,h₃,Nat.cast_nonneg (α := ℝ) l]
  linarith only [h₂,hl,mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n)
    (by linarith [hs.small] : s ≤ 1),Nat.cast_nonneg (α := ℝ) r]

theorem Layout.layers (h : Layout f Λ n j k u) : k*layersAt j Λ ≤ f.layers := by
  obtain ⟨_,_,he⟩ := h.length
  rw [he]
  exact Nat.le_add_right _ _

theorem Layout.entrance (h : Layout f Λ n j k u) (hu : u ≤ angle α j)
    (d : Rule f) (ω : Inputs) :
    |(d.ridge.site ω (middle f):ℝ)| ≤ 500*k*Dyad.radius α j := by
  refine (ridge_range h.scale d ω _ le_rfl (by omega)).trans ?_
  have he : (f.drift:ℝ) ≤ 2*k*Dyad.radius α j := by
    refine h.above.trans ?_
    rw [Dyad.radius,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.lower (angle_pos _ _).le |>.trans'
      (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  linarith only [he,h.scale.drift_real]

theorem Layout.density (h : Layout f Λ n j k u) (hΛ : 0 < Λ) (hn : 1 ≤ n)
    (hl : 6500*(n:ℝ)^2 ≤ Λ) :
    (f.layers:ℝ)*(KPZ.window 0 (200*n)).card*Road.density Λ ≤ (Λ:ℝ)/4 := by
  obtain ⟨r,hr,he⟩ := h.length
  have hm : (r:ℝ) ≤ k*2^j := by
    simpa using (Nat.cast_le (α := ℝ)).mpr
      (hr.trans (Nat.le_mul_of_pos_left _ h.positive))
  have hs : (f.layers:ℝ)*Road.density Λ ≤ 4*n := by
    rw [he,layersAt,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,cast_duration]
    have h₁ := mul_le_mul_of_nonneg_left (density_estimate hΛ).2
      (by positivity : (0:ℝ) ≤ k*2^j+r)
    linarith only [h₁,hm,h.upper]
  rw [window_card]
  push_cast
  have he' : 2*(200*(n:ℝ))+1 ≤ 401*n := by
    linarith only [(Nat.cast_le (α := ℝ)).mpr hn,show (↑(1:ℕ):ℝ)=1 by norm_num]
  have := mul_le_mul hs he' (by positivity) (by positivity)
  linarith only [this,hl,sq_nonneg (n:ℝ)]

theorem Layout.good (h : Layout f Λ n j k u) (hΛ : Fine j Λ)
    (hn : 1 ≤ n) (hl : 6500*(n:ℝ)^2 ≤ Λ)
    (hu : u ≤ angle α j) (hm : ManyEstimate α b j) (hh : b*amplitude α j*k ≤ Λ)
    (hw : b*Dyad.radius α j ≤ W/4) (he : b*amplitude α j ≤ E/2)
    (d : Rule f) (hq : d.mean Λ ≤ 2*Contact.price α j*n) :
    ManyGood Λ (layersAt j Λ) k d.ridge (middle f) W E := by
  have hq' : d.mean Λ ≤ 25*amplitude α j*k := by
    have hp := price_pos α j
    have hv : Contact.price α j * 2^j = amplitude α j := div_mul_cancel₀ _ (by positivity)
    have hx := mul_le_mul_of_nonneg_left h.lower hp.le
    have hy := congrArg (fun v => v*(k:ℝ)) hv
    linarith only [hx,hy,hq,mul_nonneg (amplitude_pos α j).le (Nat.cast_nonneg k)]
  obtain ⟨r,hr,hr'⟩ := h.length
  have h₀ := hm Λ hΛ.pos hΛ.nonneg hΛ.error k r h.positive hr hh (KPZ.window 0 (200*n))
  unfold layersAt at hr'
  rw [← hr'] at h₀
  obtain ⟨F,hF,hf,he'⟩ := h₀ (h.density hΛ.pos hn hl) (middle f) d.ridge.site d.ridge.steps
    (ridge_confined h.scale d) (h.entrance hu d) (d.ridge.charge_regular Λ _ _).2
    ((ridge_mean h.scale d Λ).le.trans hq')
  refine ⟨F,hF,hf,?_⟩
  filter_upwards [he'] with ω hω hF'
  exact (hω hF').mono (fun _ hp => hp.mono hw he)

end
end KPZ.RoadLower
