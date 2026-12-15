module

public import KPZ.RoadLower.PaidMoment

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Penalty Road Barrier

variable {h l : ℤ} {Z : Environment} {X : ℤ → ℤ} {B : Block n}

variable {θ C : ℝ} {d e l₀ : ℤ}
open scoped Classical

def gap (d e : ℤ) : ℝ := |(e:ℝ)-d|

def mark (Λ : ℕ) (θ c : ℝ) (w d : ℤ) (B : Bits D n) :=
  1 + (∑' e : ℤ, factor (3*c*gap d e)*weight Λ θ (cell w d) (cell w e) B) +
    ∑' e : ℤ, factor (-(c*gap d e))*weight Λ θ (cell w e) Set.univ B

theorem mark_one (Λ : ℕ) (θ c : ℝ) (w d : ℤ) (B : Bits D n) :
    1 ≤ mark Λ θ c w d B :=
  le_trans (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_right zero_le)

theorem mark_prefix {q : ℝ} {B : Bits D n}
    (h : factor (-(θ*q)) ≤ weight Λ θ (cell w d) (cell w e) B) (c : ℝ) :
    factor (3*c*gap d e-θ*q) ≤ mark Λ θ c w d B := by
  rw [sub_eq_add_neg,factor_add]
  refine (mul_le_mul_right h _).trans ?_
  unfold mark
  apply le_trans _ (le_add_of_nonneg_right zero_le)
  apply le_trans _ (le_add_of_nonneg_left zero_le)
  exact le_tsum (fun j => factor (3*c*gap d j)*weight Λ θ (cell w d) (cell w j) B) e

theorem mark_part {q : ℝ} {B : Bits D n}
    (h : factor (-(θ*q)) ≤ weight Λ θ (cell w e) Set.univ B) (c : ℝ) (d : ℤ) :
    factor (-(c*gap d e)-θ*q) ≤ mark Λ θ c w d B := by
  rw [sub_eq_add_neg,factor_add]
  unfold mark
  apply le_trans _ (le_add_of_nonneg_left zero_le)
  exact (mul_le_mul_right h _).trans
    (le_tsum (fun j => factor (-(c*gap d j))*weight Λ θ (cell w j) Set.univ B) e)

def segment (Λ : ℕ) (Z : Environment) (X : ℤ → ℤ) (h : ℤ) (i j : ℕ) :=
  travel Λ Z X (h+i) (j-i)

theorem segment_join (Λ : ℕ) (Z : Environment) (X : ℤ → ℤ) (h : ℤ) (hi : i ≤ n) :
    segment Λ Z X h 0 i + segment Λ Z X h i n = travel Λ Z X h n := by
  simp only [segment,Nat.cast_zero,add_zero,Nat.sub_zero,← travel_add,Nat.add_sub_of_le hi]

theorem factor_lt {x y : ℝ} (h : factor x < factor y) : x < y :=
  lt_of_not_ge (fun he => h.not_ge (factor_mono he))

theorem mark_range (hp : Paid D Z X h n) (hw : 0 < w)
    (hM : mark Λ θ c w (X h/w) (sample D (Penalty.window Z h n)) < factor t)
    (hi : i ≤ n) :
    2*c*gap (X h/w) (X (h+i)/w) < θ*travel Λ Z X h n + 2*t := by
  have h₁ := paid_weight (h := h) (Nat.zero_le i) hi (hp.part (by omega) (by omega))
    (by simpa using cell_index hw (X h) : X (h+0) ∈ cell w (X h / w))
    (cell_index hw _) Λ θ
  have h₂ := paid_weight (h := h) hi le_rfl (hp.part (by omega) (by omega))
    (cell_index hw _) (Set.mem_univ _) Λ θ
  have hf := factor_lt ((mark_prefix h₁ c).trans_lt hM)
  have hg := factor_lt ((mark_part h₂ c _).trans_lt hM)
  have hh := segment_join Λ Z X h hi
  unfold segment at hh
  rw [← hh]
  linarith only [hf,hg]

theorem mark_saving (hp : Paid D Z X h n) (hw : 0 < w)
    (hM : mark Λ θ c w (X h/w) (sample D (Penalty.window Z h n)) < factor t)
    (hij : i ≤ j) (hj : j ≤ n) :
    -(θ*segment Λ Z X h i j) < θ*travel Λ Z X h n/2 + 2*t := by
  have h₁ := paid_weight (h := h) hij hj (hp.part (by omega) (by omega))
    (cell_index hw _) (Set.mem_univ _) Λ θ
  have hf := factor_lt ((mark_part h₁ c _).trans_lt hM)
  unfold segment
  linarith only [hf,mark_range hp hw hM (hij.trans hj)]

def Calm (Λ : ℕ) (θ c b : ℝ) (w : ℤ) (Z : Environment) (X : ℤ → ℤ) (h : ℤ) (n : ℕ) :=
  (∀ i : ℕ, i ≤ n → |(X (h+i):ℝ)-X h| ≤ (b/c+1)*w) ∧
  ∀ i j : ℕ, i ≤ j → j ≤ n → -(θ*segment Λ Z X h i j) ≤ b

theorem gap_bound (hw : 0 < w) (x y : ℤ) :
    |(y:ℝ)-x| ≤ (gap (x/w) (y/w)+1)*w := by
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have h₁ := cell_move (cell_index hw x) (cell_index hw y)
  have h₂ := cell_move (cell_index hw y) (cell_index hw x)
  have hl := mul_le_mul_of_nonneg_right
    (le_abs_self (((y/w:ℤ):ℝ)-↑(x/w:ℤ))) hw'.le
  have hr := mul_le_mul_of_nonneg_right
    (neg_le_abs (((y/w:ℤ):ℝ)-↑(x/w:ℤ))) hw'.le
  rw [gap,abs_le]
  constructor <;> linarith only [hl,hr,h₁,h₂]

theorem high_of_not_calm (hp : Paid D Z X h n) (hw : 0 < w)
    (hc : 0 < c)
    (hM : mark Λ θ c w (X h/w) (sample D (Penalty.window Z h n)) < factor t)
    (hb : ¬Calm Λ θ c b w Z X h n) :
    b < θ*travel Λ Z X h n/2 + 2*t := by
  by_contra! hh
  have ht : 0 < t := factor_lt (by rw [factor_zero]; exact (mark_one _ _ _ _ _ _).trans_lt hM)
  apply hb
  refine ⟨?_,fun i j hij hj => (mark_saving hp hw hM hij hj).le.trans hh⟩
  intro i hi
  have he : gap (X h/w) (X (h+i)/w) ≤ b/c := by
    rw [le_div_iff₀ hc]
    linarith only [hh,ht,mark_range hp hw hM hi]
  exact (gap_bound hw _ _).trans (mul_le_mul_of_nonneg_right
    (add_le_add_left he _) (by positivity))

def penaltyMark (Λ : ℕ) (θ c b : ℝ) (w : ℤ) (Z : Environment) (X : ℤ → ℤ) (h : ℤ) (n : ℕ) :=
  if Calm Λ θ c b w Z X h n then (0:ℝ) else b

theorem mark_bound (hp : Paid D Z X h n) (hw : 0 < w) (hc : 0 < c)
    (Λ : ℕ) (θ b : ℝ) :
    factor ((penaltyMark Λ θ c b w Z X h n - θ*travel Λ Z X h n +
        c*gap (X h/w) (X (h+n)/w))/3) ≤
      mark Λ θ c w (X h/w) (sample D (Penalty.window Z h n)) := by
  by_contra! hM
  have hh := mark_range hp hw hM (le_refl n)
  by_cases hb : Calm Λ θ c b w Z X h n
  · have hx := factor_lt (lt_of_le_of_lt (show factor 0 ≤ mark Λ θ c w (X h/w)
        (sample D (Penalty.window Z h n)) by rw [factor_zero]; exact mark_one _ _ _ _ _ _) hM)
    have he : 0 ≤ c*gap (X h/w) (X (h+n)/w) := mul_nonneg hc.le (abs_nonneg _)
    rw [penaltyMark,ite_eq_left hb] at hh hx
    linarith only [hh,hx,he]
  have hx := high_of_not_calm hp hw hc hM hb
  rw [penaltyMark,ite_eq_right hb] at hh hx
  linarith only [hh,hx]

end
end KPZ.RoadLower
