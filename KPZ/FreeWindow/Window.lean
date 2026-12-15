module

public import KPZ.FreeWindow.Rounding

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

variable {τ : ℝ} {l h : ℕ}

theorem join_cells (hw : Regular w) (hs : Simple w) (hb : |b| < 1)
    (h : Allowed w a d π g) (hx : OnStrip b c τ R a d π) (hS : R+2 ≤ A)
    (hB : Covers B c b A n) (had : a ≤ d) (z : Rounding τ a d n)
    (hl : z.left ≤ l) (hl' : l ≤ z.right) :
    Cross (c+b*z.left) b A (cut (slices (blocks w τ n) B) z.left l)
      (π a) (π (z.time l)) (g (z.time l)-g a) := by
  let rs := slices (blocks w τ n) B
  induction l,hl using Nat.le_induction with
  | base =>
    have hi := (band_at hb (hx a (left_mem_Icc.mpr had)) z.origin hS).1
    rw [z.start,Nat.sub_self,cut,Nat.sub_self,List.take_zero]
    exact ⟨hi,by simpa using hi,Leg.wait _ _⟩
  | succ l hl ih =>
    have hl₀ := Nat.le_of_succ_le hl'
    have hn : l < n := Nat.lt_of_succ_le (hl'.trans z.within)
    have ht := z.mono (Nat.le_succ l)
    have he := z.position hl hl₀
    have hf := z.position (Nat.le.step hl) hl'
    have hg := (h _ _ he.1 ht hf.2).1
    have hg' := (h _ _ le_rfl he.1 he.2).1
    have hj := cell hw hs hb (h.sub he.1 hf.2) (hx.sub he.1 hf.2) hS hB hn
      (z.lower l hl hl') (z.upper l hl hl') ht
    have hv : l ≤ rs.length := by simpa [rs] using hn.le
    rw [← cut_center c b hl hv] at hj
    have hj' := (ih hl₀).append hj
    rw [cut_append _ hl (Nat.le_succ _),show g (z.time l)-g a +
      (g (z.time l.succ)-g (z.time l)) = g (z.time l.succ)-g a by omega] at hj'
    exact hj'

theorem window (hw : Regular w) (hs : Simple w) (hb : |b| < 1)
    (h : Allowed w a d π g) (hx : OnStrip b c τ R a d π) (hS : R+2 ≤ A)
    (hB : Covers B c b A n) (ha : τ ≤ a) (had : a ≤ d) (hd : d ≤ τ+n)
    (hcost : (profile b-m*b)*(d-a)+u+2*|profile b-m*b| <
      (g d:ℝ)-g a+(-m)*((π d:ℝ)-π a)) :
    FreeFast c b A m u (slices (blocks w τ n) B) := by
  obtain ⟨z⟩ := rounding ha had hd
  have h₀ := join_cells hw hs hb h hx hS hB had z z.order le_rfl
  rw [z.finish] at h₀
  let rs := slices (blocks w τ n) B
  have hz : z.right ≤ rs.length := by simpa [rs] using z.within
  have hl := z.order.trans hz
  refine ⟨rs.take z.left,cut rs z.left z.right,rs.drop z.right,?_,π a,π d,g d-g a,?_,?_⟩
  · have he : (rs.drop z.left).drop (z.right-z.left) = rs.drop z.right := by
      rw [List.drop_drop,Nat.add_sub_of_le z.order]
    rw [List.append_assoc,cut,← he,List.take_append_drop,List.take_append_drop]
  · rwa [List.length_take,min_eq_left hl]
  rw [cut_length hz,Nat.cast_sub z.order,Nat.cast_sub (h _ _ le_rfl had le_rfl).1]
  have h₁ := mul_le_mul (le_abs_self (profile b-m*b)) z.excess.2 z.excess.1 (abs_nonneg _)
  linarith only [hcost,h₁]

end
end KPZ.FreeWindow
