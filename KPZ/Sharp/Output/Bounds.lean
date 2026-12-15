module

public import KPZ.Sharp.Output.Read

@[expose] public section

namespace KPZ.Sharp.Output

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower

def recenter (c : Setup) (b : ℝ) : Point := (0,⌊2*b*c.f.drift⌋)

variable {g : Grid} {c : Setup} {b : ℝ}

theorem scale_time (h : FrameAt g c) : (c.f.layers:ℝ) ≤ 2*c.f.time := by
  have ht : 0 ≤ c.f.time := nonneg_of_mul_nonneg_left
    (h.time ▸ (Nat.cast_nonneg c.f.layers : (0:ℝ) ≤ c.f.layers)) (by linarith [g.s_pos])
  linarith [mul_le_mul_of_nonneg_left g.s_le ht,h.time]

theorem scale_space (h : FrameAt g c) : (c.f.drift:ℝ) ≤ c.f.space := by
  have hs : 0 ≤ c.f.space := nonneg_of_mul_nonneg_left
    (h.space ▸ c.scale.drift_real.le) g.remaining
  linarith [mul_nonneg hs g.s_pos.le,h.space]

theorem recenter_bound (c : Setup) (hb : |b| ≤ 2) : |((recenter c b).2:ℝ)| ≤ 5*c.f.drift := by
  have hd : (1:ℝ) ≤ c.f.drift := by exact_mod_cast Int.add_one_le_of_lt c.drift
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hb).1 c.scale.drift_real.le
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hb).2 c.scale.drift_real.le
  rw [recenter,abs_le]
  constructor <;> linarith only [hd,h₁,h₂,Int.floor_le (2*b*c.f.drift),
    Int.lt_floor_add_one (2*b*c.f.drift)]

theorem site_scaled (c : Setup) (t x : ℤ) :
    across c (.site t x)*c.f.drift = (c.f.slope*t-x)/2 := by
  have he : (t:ℝ)/c.f.layers * c.f.drift = c.f.slope*t := by
    rw [← c.scale.winds]
    have := c.layers
    field_simp
  rw [across,time_site,space_site,div_mul_eq_mul_div,sub_mul,he,
    div_mul_cancel₀ _ c.scale.drift_real.ne']

namespace Route

variable (r : Route g c b) {ω : Inputs} {i j t : ℤ}

theorem tracks (ω : Inputs) (t : ℤ) :
    |((r.site ω t + (recenter c b).2:ℤ):ℝ) - c.f.slope*t| ≤ (c.f.mul batch).radius := by
  have hv := abs_le.mp (show |across c (.site t (r.site ω t))-b| ≤ 20*g.s from r.site_mem ω t)
  have h₁ := mul_le_mul_of_nonneg_right hv.1 c.scale.drift_real.le
  have h₂ := mul_le_mul_of_nonneg_right hv.2 c.scale.drift_real.le
  rw [sub_mul,site_scaled] at h₁ h₂
  have h₃ := (div_le_iff₀ g.s_pos).mp r.frame.fine
  have h₄ := mul_le_mul_of_nonneg_right (scale_space r.frame) g.s_pos.le
  simp only [Frame.mul,batch,recenter,r.frame.radius,Nat.cast_ofNat,Int.cast_add,abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,Int.floor_le (2*b*c.f.drift),
    Int.lt_floor_add_one (2*b*c.f.drift)]

theorem covers_near (h : r.Covers ω t i) :
    |(t:ℝ)-i*c.f.layers| ≤ 21000*c.f.layers := by
  have hl := time_mono c (w := .site t 0) h.2.1
  have hu := time_mono c (v := .site t 0) h.2.2.le
  rw [time_site] at hl hu
  have hn : (r.groups.next ω i:ℝ) ≤ i+20000 := by exact_mod_cast r.groups.next_bound ω i
  have hs := abs_le.mp (r.mark_time ω i)
  have ht := abs_le.mp (r.mark_time ω (r.groups.next ω i))
  have hb := abs_le.mp r.center
  have hh : (0:ℝ) < c.f.layers := by exact_mod_cast c.layers
  have h₁ : (i:ℝ)-21000 ≤ t/c.f.layers := by linarith only [hl,hs,hb]
  have h₂ : (t:ℝ)/c.f.layers ≤ i+21000 := by linarith only [hu,ht,hb,hn]
  rw [abs_le]
  constructor <;> linarith only [(le_div_iff₀ hh).mp h₁,(div_le_iff₀ hh).mp h₂]

theorem near_read (h : r.Covers ω t i) {p : Point} (hp : p ∈ box c.f (slot c i) 120000)
    (hj : |t-j| ≤ 1) : (c.f.mul batch).Near j (p+recenter c b) := by
  have he := abs_le.mp (r.covers_near h)
  have ht : (1:ℝ) ≤ c.f.layers := by exact_mod_cast c.layers
  have hd : (1:ℝ) ≤ c.f.drift := by exact_mod_cast Int.add_one_le_of_lt c.drift
  have h₀ : |(t:ℝ)-j| ≤ 1 := by exact_mod_cast hj
  have h₁ : |(p.1:ℝ)-i*c.f.layers| ≤ 120000*c.f.layers := by
    simpa only [slot_eq,Int.cast_abs,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_ofNat]
      using (Int.cast_le (R := ℝ)).mpr hp.1
  have h₂ : |(p.2:ℝ)-i*c.f.drift| ≤ 120000*c.f.drift := by
    simpa only [slot_eq,Int.cast_abs,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_ofNat]
      using (Int.cast_le (R := ℝ)).mpr hp.2
  have h₃ := abs_le.mp (recenter_bound c r.center)
  have hm : |c.f.slope*t-i*c.f.drift| ≤ 21000*c.f.drift := by
    have hk := mul_le_mul_of_nonneg_left (r.covers_near h) c.scale.speed
    rw [← abs_of_nonneg c.scale.speed,← abs_mul,abs_of_nonneg c.scale.speed] at hk
    rw [← c.scale.winds]
    convert hk using 1 <;> ring_nf
  have hn : |c.f.slope*t-c.f.slope*j| ≤ 1 := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_right c.step (abs_nonneg _)).trans (by rwa [one_mul])
  simp only [Frame.Near,Frame.mul,batch,Nat.cast_ofNat,Prod.fst_add,Prod.snd_add,Int.cast_add,
    show (recenter c b).1 = 0 by rfl,add_zero,abs_le]
  constructor
  · constructor <;> linarith only [he,ht,abs_le.mp h₀,abs_le.mp h₁,scale_time r.frame]
  constructor <;> linarith only [hd,abs_le.mp h₂,h₃,abs_le.mp hm,abs_le.mp hn,scale_space r.frame]

end Route

end
end KPZ.Sharp.Output
