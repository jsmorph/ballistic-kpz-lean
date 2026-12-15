module

public import KPZ.RoadLower.Layout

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

def reserve (L : ℝ) := 8*(L+1)

theorem Layout.enough (h : Layout f Λ n j k u) (hu : 0 < u)
    (hκ : 0 < κ) (hρ : ρ^2*b = u) (hr : κ*2^j*b ≤ (4:ℝ)*r) :
    8*(κ/160)*(centers f).card ≤ ρ^2*k*(2*r+1) := by
  have h₁ := (centers_card h.scale).2.trans (mul_le_mul_of_nonneg_left h.above
    (by norm_num : (0:ℝ) ≤ 5))
  have h₂ := mul_le_mul_of_nonneg_right h.lower hu.le
  have h₃ : ρ^2*k*(κ*2^j*b) = κ*(k*2^j*u) := by rw [← hρ]; ring
  linarith only [mul_le_mul_of_nonneg_left h₁ hκ.le,mul_le_mul_of_nonneg_left h₂ hκ.le,h₃,
    mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ ρ^2*k),
    show (0:ℝ) ≤ ρ^2*k by positivity]

theorem Layout.overlap (h : Layout f Λ n j k u) (hu : 0 < u)
    (hL : 1 ≤ L) (hρ : ρ^2*b = u) (hr : 4*R+1 ≤ 5*(L+1)*2^j*b) :
    (k:ℝ)*ρ^2*(4*R+1) ≤ 20*(L+1)*(centers f).card := by
  have h₁ := h.below.trans (mul_le_mul_of_nonneg_left (centers_card h.scale).1
    (by norm_num : (0:ℝ) ≤ 2))
  have h₂ := mul_le_mul_of_nonneg_right h.upper hu.le
  have h₃ : k*ρ^2*(5*(L+1)*2^j*b) = 5*(L+1)*(k*2^j*u) := by rw [← hρ]; ring
  have hL' : 0 ≤ L+1 := by linarith
  linarith only [mul_le_mul_of_nonneg_left h₁ hL',mul_le_mul_of_nonneg_left h₂ hL',h₃,
    mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ k*ρ^2)]

theorem Layout.arches (h : Layout f Λ n j k u) (hΛ : 0 < Λ) (hκ : 0 < κ)
    (hκ' : κ ≤ 1) (hL : 1 ≤ L) (hp : 0 < p) (hE : 0 < E)
    (hu : 0 < u) (hu' : u ≤ b) (hw : 4 ≤ κ*2^j*b) (hc : reserve L*2^j*b ≤ n*u)
    (ha : ArchChance Λ (layersAt j Λ) ⌈L*2^j*b⌉₊ (κ*2^j*b) E p) :
    ∃ r : ℕ, (4:ℝ)*r ≤ f.drift ∧
      Arches Λ (layersAt j Λ) k r ⌈L*2^j*b⌉₊ (centers f) (tube f) (√(u/b))
        (κ*2^j*b) E p (κ/160) (20*(L+1)) := by
  let r := ⌊κ*2^j*b/2⌋₊
  let R := ⌈L*2^j*b⌉₊
  have hb := hu.trans_le hu'
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hr : (2:ℝ)*r ≤ κ*2^j*b := by
    linarith only [Nat.floor_le (by positivity : 0 ≤ κ*2^j*b/2)]
  have hr' : κ*2^j*b ≤ (4:ℝ)*r := by
    linarith only [Nat.lt_floor_add_one (κ*2^j*b/2),hw]
  have ht : 4 ≤ (2:ℝ)^j*b := by
    rw [mul_assoc] at hw
    exact hw.trans (mul_le_of_le_one_left (by positivity) hκ')
  have hR : (R:ℝ) ≤ (L+1)*2^j*b := by
    linarith only [ht,Nat.ceil_lt_add_one (by positivity : 0 ≤ L*2^j*b)]
  have hD : 4*((L+1)*2^j*b) ≤ f.drift := by unfold reserve at hc; linarith only [hc,h.below]
  have hρ : √(u/b) ≤ 1 := sqrt_le_one.mpr ((div_le_one hb).mpr hu')
  have he : √(u/b)^2*b=u := by rw [sq_sqrt (by positivity),div_mul_cancel₀ _ hb.ne']
  have h₁ : (4:ℝ)*r ≤ f.drift := by
    have h₂ : κ*2^j*b ≤ (L+1)*2^j*b := by
      gcongr
      linarith
    linarith only [hr,hD,h₂,h.scale.drift_real]
  refine ⟨r,h₁,hΛ,Nat.cast_pos.mp (h.scale.drift_real.trans_le (centers_card h.scale).1),
    ha,centers_in_tube h.scale (by linarith only [hR,hD]),by positivity,hρ,by positivity,hr,
    hE,by positivity,hp,h.enough hu hκ he hr',h.overlap hu hL he ?_⟩
  linarith only [hR,ht,mul_le_mul_of_nonneg_right hL
    (by positivity : (0:ℝ) ≤ 2^j*b)]

structure Basis (α b W E a κ L p : ℝ) (Λ j : ℕ) : Prop where
  pos : 0 < b
  allowance : 1 ≤ a
  loss : 0 < κ
  bounded : κ ≤ 1
  cover : 1 ≤ L
  chance : 0 < p
  height : 0 < E
  spans : W = κ*2^j*b
  wide : 4 ≤ W
  fine : Fine j Λ
  moderate : ManyEstimate α a j
  price : Contact.price α j ≤ 1
  escapes : a*Dyad.radius α j ≤ W/4
  costs : a*amplitude α j ≤ E/2
  arches : ArchChance Λ (layersAt j Λ) ⌈L*2^j*b⌉₊ W E p

theorem Basis.price_bound (H : Basis α b W E a κ L p Λ j)
    (hs : Parameters s M) (ha : Admissible M n u) (hf : 1000/s ≤ n*u)
    (hn : 6500*(n:ℝ)^2 ≤ Λ) (hl : 2*a*n ≤ Λ)
    (hc : reserve L*2^j*b ≤ n*u) (hu : u ≤ b) (hw : u ≤ angle α j)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ Contact.price α j) (hb : Road.price Λ s n u ≤ q*n) :
    fraction (κ/160) (20*(L+1)) p / 4824 * E * √(b/u) ≤ q*n := by
  have hΛ := H.fine.pos
  have h₁ := ha.positive
  have h₂ := ha.length
  have h₃ := H.pos
  have hD : Dyad.duration j ≤ n := by
    have h₄ : 1 ≤ reserve L := by unfold reserve; linarith [H.cover]
    apply (Nat.cast_le (α := ℝ)).mp
    rw [cast_duration]
    apply le_of_mul_le_mul_right _ h₃
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h₄) h₃.le).trans
      (hc.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
  obtain ⟨k,hk⟩ := layout hΛ hs ha hf hD
  obtain ⟨r,hr,hr'⟩ := hk.arches hΛ H.loss H.bounded H.cover H.chance H.height h₁ hu
    (H.spans ▸ H.wide) hc (H.spans ▸ H.arches)
  obtain ⟨d,hd⟩ := near_price hΛ hs ha hf (hb.trans_lt
    (by linarith only [mul_pos hq (Nat.cast_pos.mpr h₂)] : q*n < 2*q*n))
  have hh : a*amplitude α j*k ≤ Λ := by
    have ht := (div_le_one (by positivity : 0 < (2:ℝ)^j)).mp H.price
    have he := (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)).trans hk.upper
    linarith only [mul_le_mul_of_nonneg_left he (zero_le_one.trans H.allowance),hl]
  have hm := hk.good H.fine h₂ hn hw H.moderate hh H.escapes H.costs d
    (by linarith only [hd,mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℝ) n)])
  rw [H.spans] at hm
  have h₅ := ridge_budget hk.scale hk.radius d hk.layers hr hr' hm
  rw [div_eq_mul_inv,← sqrt_inv,inv_div] at h₅
  linarith only [h₅,hd]

end
end KPZ.RoadLower
