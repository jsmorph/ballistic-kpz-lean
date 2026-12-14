module

public import KPZ.Records.Budget

@[expose] public section

namespace KPZ.Records

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def lowerTime (l t : ℕ) := t/l*l
def upperTime (l t : ℕ) := lowerTime l t + l

variable {l n t u : ℕ}

theorem lower_le (l t : ℕ) : lowerTime l t ≤ t := Nat.div_mul_le_self _ _
theorem lt_upper (t : ℕ) (hl : 0 < l) : t < upperTime l t := Nat.lt_div_mul_add hl
theorem upper_le (l t : ℕ) : upperTime l t ≤ t+l := Nat.add_le_add_right (lower_le l t) _

theorem dvd_lower (l t : ℕ) : l ∣ lowerTime l t := dvd_mul_left _ _
theorem dvd_upper (l t : ℕ) : l ∣ upperTime l t := dvd_add (dvd_lower _ _) dvd_rfl

theorem le_lower (hl : 0 < l) (hn : l ∣ n) (ht : n ≤ t) : n ≤ lowerTime l t := by
  obtain ⟨k,rfl⟩ := hn
  rw [mul_comm] at ht ⊢
  exact Nat.mul_le_mul_right l ((Nat.le_div_iff_mul_le hl).mpr ht)

theorem upper_min (hl : 0 < l) (hn : l ∣ n) (ht : t < n) : upperTime l t ≤ n := by
  obtain ⟨k,rfl⟩ := hn
  rw [mul_comm] at ht ⊢
  rw [upperTime,lowerTime,← Nat.succ_mul]
  exact Nat.mul_le_mul_right l ((Nat.div_lt_iff_lt_mul hl).mpr ht)

theorem lower_mono (t : ℕ) (hl : 0 < l) (hn : l ∣ n) :
    lowerTime n t ≤ lowerTime l t :=
  le_lower hl (hn.trans (dvd_lower _ _)) (lower_le _ _)

theorem upper_mono (t : ℕ) (hl : 0 < l) (hn : l ∣ n) (hp : 0 < n) :
    upperTime l t ≤ upperTime n t :=
  upper_min hl (hn.trans (dvd_upper _ _)) (lt_upper _ hp)

variable {b K p c C m r : ℝ} {k₀ k L J j : ℕ} {rs : List History}

theorem Ready.last_le (h : Ready b K p k₀ k L) : last k L ≤ k := by
  have := h.level_bound (le_refl (last k L))
  omega

theorem Ready.links (h : Ready b K p k₀ k L) (hg : MeshGood c b C k L J rs)
    (hC : 0 ≤ C) (hJ : 1 ≤ J) (hcost : budget C m k J ≤ 2^k)
    (hr : |r| ≤ 8*2^k) (ht : upperTime (mesh L J) t ≤ rs.length)
    (hj : J ≤ j) (hl : j ≤ last k L) :
    Link rs c b (9*2^k) m (lowerTime (mesh L J) t) (lowerTime (mesh L j) t)
      (marker c b r (lowerTime (mesh L J) t)) (marker c b r (lowerTime (mesh L j) t))
      (budget C m k J - budget C m k (j+1)) ∧
    Link rs c b (9*2^k) m (upperTime (mesh L j) t) (upperTime (mesh L J) t)
      (marker c b r (upperTime (mesh L j) t)) (marker c b r (upperTime (mesh L J) t))
      (budget C m k J - budget C m k (j+1)) := by
  have htime : t ≤ rs.length := (lt_upper _ (mesh_pos _ _)).le.trans ht
  have hs : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  induction j, hj using Nat.le_induction with
  | base =>
    have hx := marker_band_wide c b (lowerTime (mesh L J) t) hs hr
    have hy := marker_band_wide c b (upperTime (mesh L J) t) hs hr
    have he : 0 ≤ budget C m k J - budget C m k (J+1) :=
      sub_nonneg.mpr (budget_mono hC m (Nat.le_succ _) (by
        have := h.level_bound hl
        have := h.large
        omega))
    exact ⟨Link.wait le_rfl ((lower_le _ _).trans htime) hx hx (by simpa using he),
      Link.wait le_rfl ht hy hy (by simpa using he)⟩
  | succ j hj ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have hd := mesh_dvd L (Nat.le_succ j)
    have hs := h.mesh_step hl
    have hk := hl.trans h.last_le
    have he := budget_step C m (show j+1 < k by
      have := h.level_bound hl
      have := h.large
      omega)
    constructor
    · have hx := hg.chain hC hJ hcost (hj.trans (Nat.le_succ _)) hl hk hr
        (hd.trans (dvd_lower _ t)) (dvd_lower _ t) (lower_mono t (mesh_pos _ _) hd)
        ((lower_le _ _).trans htime) (by
          have hu := lt_upper t (mesh_pos L j)
          unfold upperTime at hu
          rw [← hs]
          exact (lower_le _ _).trans hu.le)
      exact (h₁.append hx).weaken (by linarith)
    · have hy := hg.chain hC hJ hcost (hj.trans (Nat.le_succ _)) hl hk hr
        (dvd_upper _ t) (hd.trans (dvd_upper _ t))
        (upper_mono t (mesh_pos _ _) hd (mesh_pos _ _)) (h₂.order.trans ht)
        (by
          rw [← hs]
          exact (upper_le _ _).trans (Nat.add_le_add_right (lt_upper _ (mesh_pos _ _)).le _))
      exact (hy.append h₂).weaken (by linarith)

end
end KPZ.Records
