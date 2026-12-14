module

public import KPZ.Barrier.Exposure
public import KPZ.Strip
public import KPZ.Speed

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

structure Zone where
  domain : Box
  radius : ℝ
  nonneg : 0 ≤ radius

def Zone.cells (Z : Zone) (x : ℤ) := Z.domain ∩ band x Z.radius

structure Track where
  site : ℕ → ℤ
  cost : ℕ → ℝ

variable {n i j k l : ℕ} {ω ν : Sample n} {Z : Zone} {P Q : Track} {a b r : ℝ}

def Step (Z : Zone) (ω : Sample n) (i : ℕ) (P : Track) :=
  |(P.site (i+1) : ℝ) - P.site i| ≤ Z.radius ∧
  ∃ (h : i < n) (m : ℕ), Leg (ω ⟨i,h⟩ (Z.cells (P.site i))) (P.site i) (P.site (i+1)) m ∧
    P.cost (i+1) - P.cost i = speed - m

def Walk (Z : Zone) (ω : Sample n) (i j : ℕ) (P : Track) :=
  (∀ k, i ≤ k → k ≤ j → P.site k ∈ Z.domain) ∧
    ∀ k, i ≤ k → k < j → Step Z ω k P

/-- Bound every subcost on the integer cuts of the track. -/
def Low (P : Track) (i j : ℕ) (r : ℝ) := ∀ k l, i ≤ k → k ≤ l → l ≤ j → P.cost l - P.cost k ≤ r

theorem Walk.sub (h : Walk Z ω i j P) (hik : i ≤ k) (hlj : l ≤ j) : Walk Z ω k l P :=
  ⟨fun _ hu hv => h.1 _ (hik.trans hu) (hv.trans hlj),
    fun _ hu hv => h.2 _ (hik.trans hu) (hv.trans_le hlj)⟩

theorem Walk.transfer (h : Walk Z ω i j P)
    (he : ∀ k, i ≤ k → k < j → ∀ hk : k < n,
      ω ⟨k,hk⟩ (Z.cells (P.site k)) = ν ⟨k,hk⟩ (Z.cells (P.site k))) :
    Walk Z ν i j P := by
  refine ⟨h.1,?_⟩
  intro k hi hj
  obtain ⟨hr,hk,m,hl,hc⟩ := h.2 k hi hj
  exact ⟨hr,hk,m,by rwa [← he k hi hj hk],hc⟩

theorem Low.sub (h : Low P i j r) (hik : i ≤ k) (hlj : l ≤ j) : Low P k l r :=
  fun _ _ hu hv hw => h _ _ (hik.trans hu) hv (hw.trans hlj)

theorem Low.mono (h : Low P i j a) (hab : a ≤ b) : Low P i j b :=
  fun _ _ hu hv hw => (h _ _ hu hv hw).trans hab

theorem Low.nonneg (h : Low P i j r) (hij : i ≤ j) : 0 ≤ r := by
  simpa using h i i le_rfl le_rfl hij

def glue (P Q : Track) (k : ℕ) : Track where
  site j := if j ≤ k then P.site j else Q.site j
  cost j := if j ≤ k then P.cost j else Q.cost j + (P.cost k - Q.cost k)

theorem site_left (P Q : Track) (h : i ≤ k) : (glue P Q k).site i = P.site i := by
  simp [glue,h]

theorem site_right (he : P.site k = Q.site k) (h : k ≤ i) :
    (glue P Q k).site i = Q.site i := by
  rcases h.eq_or_lt with rfl|h
  · rwa [site_left _ _ le_rfl]
  simp [glue,h.not_ge]

theorem cost_left (P Q : Track) (h : i ≤ k) : (glue P Q k).cost i = P.cost i := by
  simp [glue,h]

theorem cost_right (P Q : Track) (h : k ≤ i) :
    (glue P Q k).cost i = Q.cost i + (P.cost k - Q.cost k) := by
  rcases h.eq_or_lt with rfl|h
  · rw [cost_left _ _ le_rfl]; ring
  simp [glue,h.not_ge]

theorem Walk.glue (hp : Walk Z ω i k P) (hq : Walk Z ω k j Q)
    (he : P.site k = Q.site k) : Walk Z ω i j (glue P Q k) := by
  constructor
  · intro l hi hj
    rcases le_total l k with h|h
    · rw [site_left _ _ h]
      exact hp.1 _ hi h
    rw [site_right he h]
    exact hq.1 _ h hj
  intro l hi hj
  unfold Step
  rcases lt_or_ge l k with h|h
  · rw [site_left _ _ h.le,site_left _ _ h,cost_left _ _ h.le,cost_left _ _ h]
    exact hp.2 _ hi h
  rw [site_right he h,site_right he (Nat.le_succ_of_le h),
    cost_right _ _ h,cost_right _ _ (Nat.le_succ_of_le h),add_sub_add_right_eq_sub]
  exact hq.2 _ h hj

theorem Low.glue (hp : Low P i k a) (hq : Low Q k j b) (hik : i ≤ k) (hkj : k ≤ j) :
    Low (glue P Q k) i j (a+b) := by
  intro u v hi hu hv
  rcases le_total v k with h|h
  · rw [cost_left _ _ h,cost_left _ _ (hu.trans h)]
    exact (hp _ _ hi hu h).trans (le_add_of_nonneg_right (hq.nonneg hkj))
  rw [cost_right _ _ h]
  rcases le_total k u with h'|h'
  · rw [cost_right _ _ h',add_sub_add_right_eq_sub]
    exact (hq _ _ h' hu hv).trans (le_add_of_nonneg_left (hp.nonneg hik))
  rw [cost_left _ _ h']
  linarith only [hp u k hi h' le_rfl,hq k v le_rfl h hv]

def stay (x : ℤ) : Track where
  site _ := x
  cost i := speed*i

theorem stay_walk {x : ℤ} (hx : x ∈ Z.domain) (hj : j ≤ n) :
    Walk Z ω i j (stay x) := by
  refine ⟨fun _ _ _ => hx,?_⟩
  intro k _ hk
  refine ⟨by simpa [stay] using Z.nonneg,hk.trans_le hj,0,Leg.wait _ _,?_⟩
  simp [stay,mul_add]

theorem stay_low (x : ℤ) (i j : ℕ) : Low (stay x) i j (speed*((j:ℝ)-i)) := by
  intro k l hik _ hlj
  simp only [stay,← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (by exact_mod_cast hlj)
    (by exact_mod_cast hik)) speed_pos.le

end
end KPZ.Barrier
