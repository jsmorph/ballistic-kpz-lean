module

public import KPZ.Trials.Slots

@[expose] public section

namespace KPZ.Trials

open MeasureTheory Filter Set Penalty Road Local Junction Tests Activation
open scoped Classical
noncomputable section

variable {c : Setup} {J P T D R r t k m : ℕ} {ω : Inputs} {x y z : Point} {a b u v : ℝ}

variable {F : Filter ℕ} {C : ℕ → Setup} {p : ℝ}
variable {w : Fin k → Point} {H : ℕ}
variable {j : ℤ} {ε s s' : ℝ}

structure Tolerance (k : ℕ) (v b ε : ℝ) : Prop where
  pos : 0 < ε
  small : 8*ε ≤ gap k
  speed : 4*ε*(1+b) ≤ (b-v)*gap k

theorem tolerance (k : ℕ) (hv : 0 ≤ v) (hb : v < b) :
    ∃ ε, Tolerance k v b ε := by
  have hp := gap_pos k
  have h₀ := sub_pos.mpr hb
  have h₁ : 0 < 1+b := by linarith
  refine ⟨min (gap k/8) ((b-v)*gap k/(4*(1+b))),?_⟩
  constructor
  · positivity
  · linarith only [min_le_left (gap k/8) ((b-v)*gap k/(4*(1+b)))]
  · have := (le_div_iff₀ (by positivity : 0 < 4*(1+b))).mp
        (min_le_right (gap k/8) ((b-v)*gap k/(4*(1+b))))
    linarith only [this]

theorem Tolerance.rate (h : Tolerance k v b ε) (hv : v < b) (hs : gap k ≤ s'-s) :
    v*(s'-s)+4*ε ≤ b*(s'-s-4*ε) := by
  linarith only [h.speed,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hv.le)]

theorem Tolerance.step (h : Tolerance k v b ε) (hv : 0 ≤ v) (hb : v < b)
    (hs : gap k ≤ s'-s) (hj : |(j:ℝ)| ≤ v*t) (hm : (m:ℝ) ≤ ε*t)
    (hx : Close (2*ε) t j s x) (hy : Close (2*ε) t j s' y) :
    x.1 + m ≤ y.1 ∧ |(y.2:ℝ)-x.2| ≤ b * Lower.span x y := by
  have ht := Nat.cast_nonneg (α := ℝ) t
  have hyx : (s'-s-4*ε)*t ≤ (y.1:ℝ)-x.1 := by
    linarith only [abs_le.mp hx.time,abs_le.mp hy.time]
  have hmn : x.1 + m ≤ y.1 := by
    have hm' : (x.1:ℝ)+m ≤ y.1 := by
      have he : ε ≤ s'-s-4*ε := by linarith [h.pos,h.small]
      linarith only [hyx,hm,mul_le_mul_of_nonneg_right he ht]
    exact_mod_cast hm'
  refine ⟨hmn,?_⟩
  rw [span_cast (by omega : x.1 ≤ y.1)]
  have hj' := mul_le_mul_of_nonneg_left hj ((gap_pos k).le.trans hs)
  rw [← abs_of_nonneg ((gap_pos k).le.trans hs), ← abs_mul] at hj'
  rw [abs_of_nonneg ((gap_pos k).le.trans hs)] at hj'
  apply le_trans _ (mul_le_mul_of_nonneg_left hyx (hv.trans hb.le))
  apply le_trans _ (show (v*(s'-s)+4*ε)*t ≤ b*((s'-s-4*ε)*t) from by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h.rate hb hs) ht)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hj',abs_le.mp hx.space,abs_le.mp hy.space]

theorem Placed.course (h : Placed ε t j w) (he : Tolerance k v b ε)
    (hv : 0 ≤ v) (hb : v < b) (hj : |(j:ℝ)| ≤ v*t)
    (hd : (D:ℝ) ≤ ε*t) (hm : (m:ℝ) ≤ ε*t) : Course b m D w (finish t j) := by
  have hx (i : Fin (k+1)) := he.step hv hb (between i) hj hm
    (h.start_close he.pos.le hd i) (h.stop_close he.pos.le hd i)
  exact ⟨fun i => (hx i).1,fun i => (hx i).2⟩

end
end KPZ.Trials
