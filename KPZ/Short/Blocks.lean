module

public import KPZ.Short.Endpoint
public import KPZ.StripEvent

@[expose] public section

namespace KPZ.Short

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {c b R s ε K : ℝ} {m n : ℕ} {rs us : List History}

theorem restrict_flatten {A : Box}
    (h : ∀ i : ℕ, i < rs.length → A ⊆ band (c+b*i) R) :
    (restrict A rs.flatten).Sublist (tube c b R rs) := by
  induction rs generalizing c with
  | nil => exact .slnil
  | cons r rs ih =>
    rw [tube_cons, List.flatten_cons, restrict_append]
    apply List.Sublist.append
    · rw [← restrict_restrict (show A ⊆ band c R by simpa using h 0 (by simp)) r]
      exact restrict_sublist _ _
    · apply ih
      intro i hi
      simpa only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← add_assoc, add_right_comm c]
        using h (i+1) (by simpa using hi)

theorem window_in_band (c : ℝ) (hb : |b| < 1) (hs : 1 ≤ s)
    (hm : 2*(m : ℝ) ≤ s) (hn : n ≤ m) :
    window ⌊c⌋ (10*m) ⊆ band (c+b*n) (8*s) := by
  intro x hx
  rw [mem_window, ← Nat.cast_le (α := ℝ), cast_abs_int, Int.cast_sub] at hx
  have hd : |b*n| ≤ (m : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg n) hb.le).trans (Nat.cast_le.mpr hn)
  push_cast at hx
  rw [mem_band,abs_le]
  constructor <;> linarith [(abs_le.mp hd).1,(abs_le.mp hd).2,(abs_le.mp hx).1,(abs_le.mp hx).2,
    Int.floor_le c,Int.lt_floor_add_one c]

def Block (c b s ε : ℝ) (rs : List History) :=
  ∃ k, Cross c b (8*s) rs ⌊c⌋ ⌊c+b*rs.length⌋ k ∧ (profile b-ε)*rs.length ≤ k

def Finish (c b s ε : ℝ) (m : ℕ) (rs : List History) :=
  ∃ y k, Cross c b (8*s) rs ⌊c⌋ y k ∧ (profile b-ε)*rs.length - 9*m ≤ k

theorem floor_in_band (c : ℝ) (hs : 1 ≤ s) : ⌊c⌋ ∈ band c (8*s) := by
  rw [mem_band, abs_le]
  constructor <;> linarith [Int.floor_le c, Int.lt_floor_add_one c]

theorem block_of_part (hb : |b| < 1) (hs : 1 ≤ s) (hm : 2*(m : ℝ) ≤ s)
    (hl : rs.length = m)
    (h : part b ε c m (restrict (window ⌊c⌋ (10*m)) rs.flatten)) :
    Block c b s ε rs := by
  obtain ⟨k,hk,he⟩ := h
  subst m
  exact ⟨k, ⟨floor_in_band _ hs, floor_in_band _ hs,
    hk.mono (restrict_flatten (fun _ hi => window_in_band c hb hs hm hi.le))⟩,he⟩

theorem finish_wait (c : ℝ) (hb : |b| < 1) (hε : 0 ≤ ε) (hs : 1 ≤ s)
    (hm : 2*(m : ℝ) ≤ s) (hl : rs.length ≤ m) :
    Finish c b s ε m rs := by
  refine ⟨⌊c⌋, 0, ⟨floor_in_band c hs, window_in_band c hb hs hm hl (by simp), Leg.wait _ _⟩, ?_⟩
  have hp : profile b - ε ≤ 9 := by linarith [profile_upper hb.le, speed_le_nine]
  have hn : (rs.length : ℝ) ≤ m := Nat.cast_le.mpr hl
  linarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg rs.length)]

theorem Finish.prepend (h : Block c b s ε rs) (g : Finish (c+b*rs.length) b s ε m us) :
    Finish c b s ε m (rs ++ us) := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨y,l,hl,hf⟩ := g
  exact ⟨y,k+l,hk.append hl,by rw [List.length_append, Nat.cast_add, Nat.cast_add]; linarith⟩

theorem Finish.rare (h : Finish 0 b s ε m rs) (hK : ε*rs.length + 9*m < K*s) :
    RareTest b K s rs := by
  obtain ⟨y,k,hk,he⟩ := h
  exact ⟨_,y,k,hk,by linarith⟩

end
end KPZ.Short
