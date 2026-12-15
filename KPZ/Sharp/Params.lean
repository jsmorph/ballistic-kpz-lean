module

public import KPZ.Panels.WindowsExact
public import KPZ.Separation.Sharp
public import KPZ.Road.Floor

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests

structure Grid where
  d : ℕ
  large : 100 ≤ d

namespace Grid

def s (g : Grid) : ℝ := 1 / g.d

def rows (g : Grid) := 12800*g.d

def modulus (g : Grid) := g.rows*g.d

def σ (g : Grid) : ℝ := 1/g.rows

def speed (g : Grid) : ℝ := (1+g.s)/(1-g.s)

variable (g : Grid)

theorem positive : 0 < g.d := by have := g.large; omega

theorem rows_pos : 0 < g.rows := Nat.mul_pos (by decide) g.positive

theorem modulus_pos : 0 < g.modulus := Nat.mul_pos g.rows_pos g.positive

theorem s_pos : 0 < g.s := one_div_pos.mpr (Nat.cast_pos.mpr g.positive)

theorem s_le : g.s ≤ 1/100 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast g.large)

theorem s_mul : g.s*g.d = 1 := one_div_mul_cancel (Nat.cast_pos.mpr g.positive).ne'

theorem σ_pos : 0 < g.σ := one_div_pos.mpr (Nat.cast_pos.mpr g.rows_pos)

theorem σ_mul : g.σ*g.rows = 1 := one_div_mul_cancel (Nat.cast_pos.mpr g.rows_pos).ne'

theorem s_eq : g.s = 12800*g.σ := by
  have := g.positive
  unfold s σ rows
  push_cast
  field_simp

theorem remaining : 0 < 1-g.s := by linarith [g.s_le]

theorem above : 1 < g.speed := by
  rw [speed,lt_div_iff₀ g.remaining]
  linarith [g.s_pos]

theorem speed_pos : 0 < g.speed := zero_lt_one.trans g.above

theorem speed_le : g.speed ≤ 2 := by
  rw [speed,div_le_iff₀ g.remaining]
  linarith [g.s_le]

theorem params : Parameters g.s g.modulus := by
  refine ⟨g.s_pos,by linarith [g.s_le],g.modulus_pos,g.rows,?_⟩
  rw [modulus,Nat.cast_mul,mul_left_comm,s_mul,mul_one]

theorem parts {n : ℕ} (hn : g.modulus ∣ n) :
    g.rows ∣ n ∧ ∃ k : ℕ, g.rows ∣ k ∧ (k:ℝ) = g.s*n := by
  obtain ⟨i,rfl⟩ := hn
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,g.rows*i,dvd_mul_right _ _,
    by rw [Nat.cast_mul,Nat.cast_mul,modulus,Nat.cast_mul,← mul_assoc,
      mul_left_comm g.s,s_mul,mul_one]⟩

end Grid

variable {g : Grid} {Λ n m : ℕ} {w β : ℝ}

structure FrameAt (g : Grid) (c : Setup) : Prop where
  time_int : g.rows ∣ c.f.layers
  space_int : (g.rows:ℤ) ∣ c.f.drift
  shift_int : ∃ i : ℤ, (i:ℝ)*g.rows = c.f.space
  speed_int : ∃ i : ℤ, (i:ℝ) = g.speed*c.f.drift
  time : (c.f.layers:ℝ) = c.f.time*(1+g.s)
  space : (c.f.drift:ℝ) = c.f.space*(1-g.s)
  radius : c.f.radius = c.f.space*g.s/1000
  fine : 100000/g.s ≤ c.f.drift

theorem frameAt {c : Setup} (hw : Admissible g.modulus n w)
    (hf : c.f = frame c.Λ g.s n w) (hl : 1000000/g.s ≤ n*w) : FrameAt g c := by
  obtain ⟨h₁,t,ht,he⟩ := g.parts hw.time
  obtain ⟨x,hx,hx'⟩ := hw.space
  obtain ⟨h₂,j,hj,hj'⟩ := g.parts hx
  have ht' : (frame c.Λ g.s n w).layers = (n+t)*c.Λ^10 := by
    rw [← Nat.cast_inj (R := ℝ),frame_layers c.Λ g.params hw,Nat.cast_mul,Nat.cast_add,
      Nat.cast_pow,he]
    ring
  have hs' : (frame c.Λ g.s n w).drift = x-(j:ℤ) := by
    rw [← Int.cast_inj (α := ℝ),frame_drift c.Λ g.params hw,Int.cast_sub,
      Int.cast_natCast,Int.cast_natCast,hj',hx']
    ring
  constructor
  · rw [hf,ht']
    exact dvd_mul_of_dvd_left (dvd_add h₁ ht) _
  · rw [hf,hs']
    exact dvd_sub (by exact_mod_cast h₂) (by exact_mod_cast hj)
  · obtain ⟨k,hk⟩ := h₂
    refine ⟨(k:ℤ),?_⟩
    rw [hf,Int.cast_natCast,mul_comm,← Nat.cast_mul,← hk,hx']
    rfl
  · refine ⟨(x:ℤ)+j,?_⟩
    rw [hf,Int.cast_add,Int.cast_natCast,Int.cast_natCast,hj',hx',frame_drift c.Λ g.params hw,
      Grid.speed]
    have := g.remaining
    field_simp
  · rw [hf,frame_layers c.Λ g.params hw]
    change _ = (n:ℝ)*c.Λ^10*(1+g.s)
    ring
  · rw [hf,frame_drift c.Λ g.params hw]; rfl
  · rw [hf]; rfl
  rw [hf,frame_drift c.Λ g.params hw]
  have hh : 100000/g.s ≤ (n:ℝ)*w/10 := by
    apply le_trans _ (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 10))
    exact le_of_eq (by ring)
  linarith [mul_le_mul_of_nonneg_left g.s_le
    (mul_nonneg (Nat.cast_nonneg n) hw.positive.le)]

theorem setup_exists (hΛ : 0 < Λ) (hw : Admissible g.modulus n w)
    (hl : 1000000/g.s ≤ n*w) (hb : 0 < β) (hp : price Λ g.s n w < β) :
    ∃ c : Setup, c.Λ = Λ ∧ c.f = frame Λ g.s n w ∧ c.β = β := by
  have hf := (div_le_div_of_nonneg_right (by norm_num : (1000:ℝ) ≤ 1000000)
    g.s_pos.le).trans hl
  obtain ⟨r,hr⟩ := near_price hΛ g.params hw hf hp
  have hs := frame_scale hΛ g.params hw hf
  exact ⟨⟨Λ,_,r,β,hΛ,hb,{hs with duration := le_rfl,steps := le_rfl},
    frame_speed hΛ g.params hw,hr.le⟩,rfl,rfl,rfl⟩

theorem at_speed {c : Setup} (hw : Admissible g.modulus n w)
    (hf : c.f = frame c.Λ g.s n w) :
    tick c = n*(1+g.s) ∧ pace c*g.speed = w := by
  have ht : tick c = n*(1+g.s) := by
    rw [tick,hf,frame_duration c.valid g.params hw]
  refine ⟨ht,?_⟩
  rw [pace,ht,hf,frame_drift c.Λ g.params hw,Grid.speed]
  have := hw.length
  have := g.s_pos
  have := g.remaining
  field_simp

end
end KPZ.Sharp
