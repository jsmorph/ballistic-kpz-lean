module

public import KPZ.Recovery.Frame

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Penalty Road Local Junction Tests Realize
open scoped Classical
noncomputable section

variable {c : Setup} {M n T j P Λ : ℕ} {s u w ξ δ z D : ℝ}

structure Rounded (P T j : ℕ) (s u z ξ : ℝ) : Prop where
  large : 100000 ≤ T
  room : 2*nodeRadius P ≤ T
  positive : 0 < z
  upper : z ≤ 1
  exact : z*T = j
  close : |u-z| ≤ ξ
  ends : 2*(nodeRadius P:ℝ) ≤ s*j/1000
  path : 2+3*ξ*T ≤ s*j/1000

theorem round_width (P : ℕ) (hs : 0 < s) (hu : 0 < u) (hu' : u ≤ 1)
    (hx : 0 < ξ) (hx' : ξ ≤ s*u/10000) (hd : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, ∃ (j : ℕ) (z : ℝ), Rounded P T j s u z ξ ∧
      |(j:ℝ)-u*T| ≤ δ*T ∧ |u-z| ≤ δ := by
  filter_upwards [eventually_ge_atTop 100000,eventually_ge_atTop (2*nodeRadius P),
    Hull.eventual_small 2 hu,Hull.eventual_small (2+2*nodeRadius P) hx,Hull.eventual_small 1 hd]
    with T ht hr h₁ h₂ h₃
  let j := ⌊u*T⌋₊
  have ht' : 0 < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hl : (j:ℝ) ≤ u*T := Nat.floor_le (by positivity)
  have hh : u*T < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : 0 < (j:ℝ) := by linarith only [h₁,hh]
  let z := (j:ℝ)/T
  have he : z*T = j := div_mul_cancel₀ _ ht'.ne'
  have hb : z ≤ u := (div_le_iff₀ ht').mpr hl
  have hm : |u-z| * T ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hb),sub_mul,he]
    linarith only [hh]
  have hc : 5*ξ*T ≤ s*j/1000 := by
    linarith only [mul_le_mul_of_nonneg_right hx' ht'.le,
      mul_le_mul_of_nonneg_left (show u*T ≤ 2*j by linarith only [h₁,hh]) hs.le]
  refine ⟨j,z,⟨ht,hr,div_pos hp ht',hb.trans hu',he,?_,?_,?_⟩,?_,
    le_of_mul_le_mul_right (hm.trans h₃) ht'⟩
  · apply le_of_mul_le_mul_right _ ht'
    linarith only [hm,h₂,Nat.cast_nonneg (α := ℝ) (nodeRadius P)]
  · linarith only [h₂,hc,Nat.cast_nonneg (α := ℝ) (nodeRadius P)]
  · linarith only [h₂,hc,Nat.cast_nonneg (α := ℝ) (nodeRadius P)]
  rw [abs_le]
  constructor <;> linarith only [hl,hh,h₃]

theorem Rounded.price (r : Rounded P T j s u z ξ) (hs : Parameters s M)
    (h : Admissible M n w) (hf : c.f = frame c.Λ s n w)
    (ho : Offer c P T j (strip c u 0 (ξ*T)) D) :
    Admissible M (T*n) (z*w) ∧ Road.price c.Λ s (T*n) (z*w) ≤ c.β*(D*T) := by
  have ha := rescale h (show 0 < T by have := r.large; omega) r.positive r.upper r.exact
  obtain ⟨X,hi,hx,hh⟩ := ho
  let l : Link c := ⟨P,T,j,_,r.large,X,hi,hh⟩
  let f := frame c.Λ s (T*n) (z*w)
  have hp : f.period = l.origin 1 := by
    rw [Link.origin,Link.block_one,Setup.base]
    change _ = ((T:ℤ)*c.f.layers,(j:ℤ)*c.f.drift)
    unfold f
    rw [Frame.period,hf,lengths hs h ha,widths hs h ha _ r.exact,Nat.cast_mul]
  obtain ⟨ht,hw,hr⟩ := size_bounds hs ha c.Λ
  have hfit : l.Fits f := by
    refine ⟨hp,frame_winds c.valid hs ha,r.room,ht,hw,hr,?_⟩
    have hc := clearance hs h hf r.exact
    have hd := c.scale.drift_real.le
    intro p hq
    apply source_bound (show nodeRadius P ≤ T by have := r.room; omega)
      (by rw [abs_of_pos r.positive]; exact r.upper) (by exact_mod_cast r.exact) r.close
      (slope hs h hf T z) _ _ hq
    · exact (mul_le_mul_of_nonneg_right r.ends hd).trans hc
    exact (mul_le_mul_of_nonneg_right r.path hd).trans hc
  exact ⟨ha,(Road.price_le c.valid hfit.rule).trans
    (hfit.mean_le.trans (mul_le_mul_of_nonneg_left hx c.positive.le))⟩

end
end KPZ.Recovery
