module

public import KPZ.Centered.Adjusted
public import KPZ.Centered.Lower

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Barrier PressureBlocks

def Wide (s : ℝ≥0) :=
  ∀ r : ℝ≥0, s ≤ r → ∀ x : ℤ, |(x:ℝ)| ≤ r/2 →
    |(x:ℝ)| / spatialWidth r - 1 ≤ B r x / beta r

theorem wide_eventually : ∀ᶠ s : ℝ≥0 in atTop, Wide s := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (mean_linear (by norm_num : (1:ℝ)/2 < 1))
  filter_upwards [eventually_ge_atTop a] with s hs r hr x hx
  exact ha r (hs.trans hr) x (by linarith)

structure Layout (n : ℕ) (s t : ℝ≥0) (y : ℤ) (C D v H R : ℝ) : Prop where
  partition : t = n*s
  size : 1 ≤ n
  pos : 0 < s
  cone : |(y:ℝ)| ≤ t/2
  wide : Wide s
  constant : 1 ≤ C
  radius : 1 ≤ D
  tail : 1 ≤ v
  mean : B t y ≤ R
  front : C*(H+(2+C)*v*beta t) ≤ R
  total : C*(H+n*(C*v*beta s))+n*beta s ≤ R
  small : R < speed*s
  tube : n*(1+R/beta t) ≤ D

structure Good (n : ℕ) (s t : ℝ≥0) (y : ℤ) (C D E v H : ℝ) (ω : Sample n) : Prop where
  coherent : Coherent ω
  depths : ∀ i ≤ n, FiniteDepth (slab 0 i ω) 0
  finite : ∀ i x, FiniteDepth (ω i) x
  reach : passageScore 0 y (slab 0 n ω) ≠ ⊥
  bound : Q0 t 0 y (slab 0 n ω) ≤ H
  starts : ∀ i : Fin n, 0 < i.val → Lower (i.val*s) 1 C v (slab 0 i ω)
  ends : ∀ i : Fin n, slab i n ω ∉ offers (((n-i.val:ℕ):ℝ≥0)*s) Set.univ {y} (-(2*v*beta t))
  lower : ∀ i, Lower s D C v (ω i)
  pairs : ∀ i, EveryPair s D E (ω i)

variable {n : ℕ} {s t r : ℝ≥0} {y : ℤ} {C D E v H R : ℝ} {ω : Sample n}

theorem Layout.le (h : Layout n s t y C D v H R) : s ≤ t := by
  rw [h.partition]
  exact le_mul_of_one_le_left h.pos.le (by exact_mod_cast h.size)

theorem Layout.distance (h : Layout n s t y C D v H R) (hs : s ≤ r) (hr : r ≤ t)
    (x : ℤ) (hx : |(x:ℝ)| ≤ r/2) (hb : B r x ≤ R) :
    |(x:ℝ)| ≤ D*spatialWidth s := by
  have hr' := h.pos.trans_le hs
  have ht := hr'.trans_le hr
  have hR := (B_nonneg r x).trans hb
  have hp := beta_pos t
  have hq := beta_pos r
  have hu := h.wide r hs x hx
  rw [sub_le_iff_le_add,div_le_iff₀ (spatialWidth_pos hr'),add_mul,one_mul] at hu
  have hw : spatialWidth t ≤ (n:ℝ)*spatialWidth s := by
    have he : (t:ℝ) = n*(s:ℝ) := by rw [h.partition,NNReal.coe_mul,NNReal.coe_natCast]
    rw [spatialWidth,spatialWidth,he,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (angularWidth_antitone h.pos h.le) s.coe_nonneg) (Nat.cast_nonneg _)
  have hw' : spatialWidth r / beta r ≤ spatialWidth t / beta t := by
    rw [div_le_div_iff₀ hq hp]
    have hh := (spatialWidth_ratio hr' hr).2
    rwa [div_le_div_iff₀ (spatialWidth_pos ht) hp,mul_comm (beta r)] at hh
  calc
    _ ≤ B r x / beta r * spatialWidth r + spatialWidth r := hu
    _ = B r x * (spatialWidth r / beta r) + spatialWidth r := by ring
    _ ≤ R * (spatialWidth t / beta t) + spatialWidth t := add_le_add
      (mul_le_mul hb hw' (div_nonneg (spatialWidth_pos hr').le hq.le) hR)
      (spatialWidth_mono hr' hr)
    _ = (1+R/beta t)*spatialWidth t := by ring
    _ ≤ (1+R/beta t)*(n*spatialWidth s) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = n*(1+R/beta t)*spatialWidth s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.tube (spatialWidth_pos h.pos).le

theorem Layout.short (h : Layout n s t y C D v H R) (hs : s ≤ r) {x : ℤ}
    (hb : reference r x ≤ R) : |(x:ℝ)| ≤ r/2 := by
  by_contra hn
  rw [reference,ite_eq_right hn] at hb
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) speed_pos.le))
    (hb.trans_lt h.small)


structure Optimal (n : ℕ) (s t : ℝ≥0) (y : ℤ) (ω : Sample n) (P : Track) : Prop where
  trip : ∃ A, Trip A (fun i => ω i A) P
  start : P.site 0 = 0
  finish : P.site n = y
  value : adjusted P s 0 n ≤ Q0 t 0 y (slab 0 n ω)

variable {P : Track}

theorem Good.optimal (h : Layout n s t y C D v H R) (g : Good n s t y C D E v H ω) :
    ∃ P, Optimal n s t y ω P := by
  obtain ⟨A,P,hp,hx,hy,hq⟩ := maximizing_track g.coherent g.reach h.partition
  exact ⟨P,⟨A,hp⟩,hx,hy,hq⟩

theorem Good.location (h : Layout n s t y C D v H R) (g : Good n s t y C D E v H ω)
    (p : Optimal n s t y ω P) (i : ℕ) (hi : i ≤ n) :
    |(P.site i:ℝ)| ≤ D*spatialWidth s := by
  rcases hi.eq_or_lt with rfl|hi
  · rw [p.finish]
    exact h.distance h.le le_rfl y h.cone h.mean
  rcases Nat.eq_zero_or_pos i with rfl|hi'
  · rw [p.start,Int.cast_zero,abs_zero]
    exact mul_nonneg (zero_le_one.trans h.radius) (spatialWidth_pos h.pos).le
  obtain ⟨A,hp⟩ := p.trip
  have hs : s ≤ i*s := le_mul_of_one_le_left h.pos.le (by exact_mod_cast hi')
  have ht : (i:ℝ≥0)*s ≤ t := by
    rw [h.partition]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) h.pos.le
  have h₀ : -(2*v*beta t) ≤ adjusted P s i n := by
    obtain ⟨k,hk,he⟩ := adjusted_leg hp s hi.le le_rfl
    rw [p.finish] at hk
    rw [he]
    exact le_of_not_gt fun hl => g.ends ⟨i,hi⟩
      ⟨_,Set.mem_univ _,_,Set.mem_singleton _,A,k,hk,hl⟩
  have h₁ : Q0 (i*s) 0 (P.site i) (slab 0 i ω) ≤ H+2*v*beta t := by
    obtain ⟨k,hk,he⟩ := adjusted_leg hp s (Nat.zero_le i) hi.le
    rw [Nat.sub_zero] at he
    rw [p.start] at hk
    refine ((leg_price (g.depths i hi.le) hk (i*s)).2.trans_eq he.symm).trans ?_
    have hu := (adjusted_add P s 0 i n).le.trans (p.value.trans g.bound)
    linarith only [h₀,hu]
  have hb : reference (i*s) (P.site i) ≤ R := by
    obtain ⟨k,hk,_⟩ := adjusted_leg hp s (Nat.zero_le i) hi.le
    rw [p.start] at hk
    have hr := (leg_price (g.depths i hi.le) hk (i*s)).1
    have hb := g.starts ⟨i,hi⟩ hi' _ _ (by
      rw [Int.cast_zero,abs_zero,one_mul];exact (spatialWidth_pos (h.pos.trans_le hs)).le) hr
    rw [sub_zero] at hb
    refine hb.trans (le_trans ?_ h.front)
    have hc := zero_le_one.trans h.constant
    apply mul_le_mul_of_nonneg_left _ hc
    have hm := mul_le_mul_of_nonneg_left (beta_mono (h.pos.trans_le hs) ht)
      (mul_nonneg hc (zero_le_one.trans h.tail))
    linarith only [h₁,hm]
  exact h.distance hs ht _ (h.short hs hb) ((reference_lower _ _).trans hb)

end
end KPZ.Centered
