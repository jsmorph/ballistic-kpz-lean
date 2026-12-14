module

public import KPZ.Records.Rounding

@[expose] public section

namespace KPZ.Records

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {b K p c C m s : ℝ} {k₀ k L J a d t l : ℕ} {x : ℤ} {rs : List History}

theorem site_nearby (hb : |b| < 1) (hx : x ∈ band (c+b*t) (6*s)) (hs : (l:ℝ) ≤ s)
    (h₁ : a ≤ t+l) (h₂ : t ≤ a+l) : x ∈ band (c+b*a) (8*s) := by
  have h₁' : (a:ℝ) ≤ t+l := by exact_mod_cast h₁
  have h₂' : (t:ℝ) ≤ a+l := by exact_mod_cast h₂
  have hd : |b*((a:ℝ)-t)| ≤ s := by
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) hb.le).trans
    rw [abs_le]
    constructor <;> linarith
  rw [mem_band,abs_le] at hx ⊢
  rw [abs_le] at hd
  constructor <;> linarith [Nat.cast_nonneg l (α := ℝ)]

theorem short_wait (hb : |b| < 1) (ha : a ≤ d) (hd : d ≤ rs.length) (hl : d ≤ a+l)
    (hx : x ∈ band (c+b*a) (8*s)) (hy : x ∈ band (c+b*d) (8*s)) :
    Link rs c b (9*s) m a d x x ((9+|m|)*l) := by
  rw [mem_band] at hx hy
  have hs : 0 ≤ s := by linarith [(abs_nonneg _).trans hx]
  refine Link.wait ha hd (mem_band.mpr (by linarith)) (mem_band.mpr (by linarith)) ?_
  have hm : |m*b| ≤ |m| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hb.le
  have hrate : profile b - m*b ≤ 9+|m| := by
    linarith [profile_upper hb.le,speed_le_nine,(abs_le.mp hm).1]
  have hl' : (d:ℝ) - a ≤ l := by
    rw [sub_le_iff_le_add',← Nat.cast_add]
    exact_mod_cast hl
  have h0 : 0 ≤ (d:ℝ) - a := sub_nonneg.mpr (Nat.cast_le.mpr ha)
  exact mul_le_mul hrate hl' h0 (by positivity)

def allowance (C m : ℝ) (k L J : ℕ) :=
  budget C m k J + (9+|m|)*mesh L (last k L)

theorem Ready.endpoints (h : Ready b K p k₀ k L) (hg : MeshGood c b C k L J rs)
    (hb : |b| < 1) (hC : 0 ≤ C) (hJ : 1 ≤ J) (hl : J ≤ last k L)
    (hcost : budget C m k J ≤ 2^k) (hs : (mesh L (last k L) : ℝ) ≤ 2^k)
    (ht : upperTime (mesh L J) t ≤ rs.length) (hx : x ∈ band (c+b*t) (6*2^k)) :
    (∃ w, Link rs c b (9*2^k) m (lowerTime (mesh L J) t) t w x (allowance C m k L J)) ∧
    (∃ z, Link rs c b (9*2^k) m t (upperTime (mesh L J) t) x z (allowance C m k L J)) := by
  let l := mesh L (last k L)
  have hp : 0 < l := mesh_pos _ _
  have hq : t ≤ rs.length := (lt_upper _ (mesh_pos _ _)).le.trans ht
  have hx' : x ∈ band (c+b*t) (8*2^k) := site_nearby hb hx hs (by omega) (by omega)
  have hn := budget_nonneg hC m k (last k L+1)
  constructor
  · let a := lowerTime l t
    have ha : a ≤ t := lower_le _ _
    have ha' : t ≤ a+l := (lt_upper t hp).le
    have hw := site_nearby hb hx (l := l) hs (ha.trans (Nat.le_add_right _ _)) ha'
    have hlink := (h.links hg hC hJ hcost (mem_band.mp hw) ht hl le_rfl).1
    rw [marker_eq] at hlink
    refine ⟨_,(hlink.append (short_wait hb ha hq ha' hw hx')).weaken ?_⟩
    unfold allowance l
    linarith
  · let d := upperTime l t
    have hd : t ≤ d := (lt_upper _ hp).le
    have hd' : d ≤ t+l := upper_le _ _
    have hw := site_nearby hb hx (l := l) hs hd' (hd.trans (Nat.le_add_right _ _))
    have hlink := (h.links hg hC hJ hcost (mem_band.mp hw) ht hl le_rfl).2
    rw [marker_eq] at hlink
    refine ⟨_,((short_wait hb hd (hlink.order.trans ht) hd' hx' hw).append hlink).weaken ?_⟩
    unfold allowance l
    linarith


theorem eventual_bounds {ε : ℝ} (m : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ k₀ L, Ready b K p k₀ k L →
      J ≤ last k L ∧ budget C m k J ≤ 2^k ∧ (mesh L (last k L) : ℝ) ≤ 2^k ∧
      allowance C m k L J ≤ ε*2^k/4 := by
  have h₁ : 0 < min 1 (ε/8) := by positivity
  have h₂ : 0 < min 1 (ε/8/(9+|m|)) := by positivity
  filter_upwards [eventually_ge_atTop 1,budget_small hC m h₁] with J hJ hB
  refine ⟨hJ,?_⟩
  filter_upwards [eventually_last J,cutoff_small h₂] with k hl hs k₀ L h
  have hj := hl L h.linear
  have hb := hB k (hj.trans h.last_le)
  have hf : (mesh L (last k L) : ℝ) ≤ 16*2^cutoff k := by exact_mod_cast h.mesh_last.le
  have hp : (0:ℝ) ≤ 2^k := by positivity
  refine ⟨hj,?_,?_,?_⟩
  · exact hb.trans (mul_le_of_le_one_left hp (min_le_left _ _))
  · exact hf.trans (hs.trans (mul_le_of_le_one_left hp (min_le_left _ _)))
  · have hc := hb.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp)
    have hw := (hf.trans hs).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hw
    unfold allowance
    linarith

end
end KPZ.Records
