module

public import KPZ.FreeWindow.Chance
public import KPZ.FastStrip
public import KPZ.Records.Minimum

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

def First (b K p : ℝ) (s L : ℕ) : Prop :=
  1 ≤ L ∧ chance b K s L ≤ p ∧ ∀ n : ℕ, 1 ≤ n → n < L → p < chance b K s n

structure RecordAt (b K p : ℝ) (k₀ k L : ℕ) : Prop where
  start : k₀ ≤ k
  first : First b K p (2^k) L
  prior : ∀ j : ℕ, j ≤ k-k₀ → ∃ l, First b K p (2^(k-j)) l ∧ L ≤ 16^j*l

theorem cubic (hb : |b| < 1) (hK : 0 ≤ K) (hp : 0 < p) :
    ∀ᶠ s : ℕ in atTop, chance b K s (s^3) < p := by
  filter_upwards [Compression.cubic_rare (show 1 ≤ (2 : ℕ) by decide) hb
    ⟨le_rfl,slope_order hb⟩ (fast_strip hb (.inl rfl)) hK hp, eventually_ge_atTop 1]
    with s h hs
  exact (chance_le hb hK hs _).trans_lt h

theorem first_eventually (hb : |b| < 1) (hK : 0 ≤ K) (hp : 0 < p) :
    ∀ᶠ s : ℕ in atTop, ∃ L, First b K p s L ∧ L ≤ s^3 := by
  classical
  filter_upwards [cubic hb hK hp,eventually_ge_atTop 1] with s h hs
  have hc : 1 ≤ s^3 ∧ chance b K s (s^3) ≤ p := ⟨Nat.one_le_pow _ s hs,h.le⟩
  have h₀ : ∃ n, 1 ≤ n ∧ chance b K s n ≤ p := ⟨_,hc⟩
  refine ⟨Nat.find h₀, ⟨(Nat.find_spec h₀).1, (Nat.find_spec h₀).2, ?_⟩, Nat.find_min' h₀ hc⟩
  exact fun n hn hlt => lt_of_not_ge fun he => Nat.find_min h₀ hlt ⟨hn,he⟩

theorem exists_records (hb : |b| < 1) (hK : 0 ≤ K) (hp : 0 < p) :
    ∃ k₀, ∃ᶠ k : ℕ in atTop, ∃ L, RecordAt b K p k₀ k L := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 2 by decide)
  obtain ⟨k₀,h⟩ := eventually_atTop.mp (ht.eventually (first_eventually hb hK hp))
  choose! f hf using h
  refine ⟨k₀,(frequent_minima (k₀ := k₀) (f := f)
    (fun k hk => ⟨(hf k hk).1.1,(hf k hk).2⟩)).mono ?_⟩
  rintro k ⟨hk,hh⟩
  exact ⟨f k,hk,(hf k hk).1,fun j hj => ⟨_,(hf (k-j) (by omega)).1,hh j hj⟩⟩

theorem ready (hb : |b| < 1) (hK : 100 ≤ K) (hp : 0 < p) (hp' : p < 1) (k₀ : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, RecordAt b K p k₀ k L → Ready b K p (k₀+1) (k+1) L := by
  have hK' : 0 ≤ K := by linarith
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 2 by decide)
  filter_upwards [ht.eventually (cubic hb hK' hp),eventually_ge_atTop (4*(k₀+1))]
    with k h hk L hl
  refine ⟨?_,?_,by omega,by omega,?_⟩
  · have h₁ : L ≤ (2^k)^3 := le_of_not_gt fun he =>
      h.not_ge (hl.first.2.2 _ (Nat.succ_le_of_lt (by positivity)) he).le
    exact h₁.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) _)
  · intro j n hj hn hlt
    obtain ⟨l,h₀,he⟩ := hl.prior j (by omega)
    have hnl : n < l := lt_of_not_ge fun hle => hlt.not_ge
      (he.trans (Nat.mul_le_mul_left _ hle))
    rw [show k+1-j = k-j+1 by omega,pow_succ']
    exact (h₀.2.2 n hn hnl).trans_le (chance_le hb hK' (Nat.succ_le_of_lt (by positivity)) n)
  · rw [pow_succ']
    by_contra! hlt
    have h₁ := hl.first.2.1
    rw [short_chance hb hK (Nat.succ_le_of_lt (by positivity)) hlt.le] at h₁
    exact hp'.not_ge h₁

end
end KPZ.FreeWindow
