module

public import KPZ.FreeWindow.Partition

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

variable {τ : ℝ} {l : ℕ}

def OnStrip (b c τ R a d : ℝ) (π : ℝ → ℤ) :=
  ∀ u ∈ Icc a d, |(π u:ℝ)-(c+b*(u-τ))| ≤ R

theorem OnStrip.sub (h : OnStrip b c τ R a d π) (he : a ≤ e) (hf : f ≤ d) :
    OnStrip b c τ R e f π :=
  fun u hu => h u ⟨he.trans hu.1,hu.2.trans hf⟩

theorem band_at (hb : |b| < 1) (hx : |(i:ℝ)-(c+b*(u-τ))| ≤ R)
    (ht : |u-(τ+v)| ≤ 1) (hS : R+2 ≤ A) :
    i ∈ band (c+b*v) A ∧ ∀ M : Move, M.dest i ∈ band (c+b*v) A := by
  have hy : |(i:ℝ)-(c+b*v)| ≤ R+1 := by
    apply (abs_sub_le _ (c+b*(u-τ)) _).trans
    refine add_le_add hx ?_
    rw [add_sub_add_left_eq_sub,← mul_sub,sub_sub,abs_mul]
    exact (mul_le_mul hb.le ht (abs_nonneg _) zero_le_one).trans (by norm_num)
  simp only [mem_band,abs_le] at hy ⊢
  constructor
  · constructor <;> linarith
  intro M
  cases M <;> simp only [Move.dest,Int.cast_sub,Int.cast_add,Int.cast_one] <;>
    constructor <;> linarith

theorem singleton (hl : l < n) (w : ℝ → Slice) (B : Box) (τ : ℝ) :
    cut (slices (blocks w τ n) B) l (l+1) =
      [read w (τ+l) (τ+((l:ℝ)+1)) B] := by
  have h₀ : l < (slices (blocks w τ n) B).length := by simpa
  rw [cut,Nat.add_sub_cancel_left,List.drop_eq_getElem_cons h₀]
  simp [slices,blocks,Barrier.RealTime.rows,timeline]

theorem cell (hw : Regular w) (hs : Simple w) (hb : |b| < 1)
    (h : Allowed w a d π g) (hx : OnStrip b c τ R a d π) (hS : R+2 ≤ A)
    (hB : Covers B c b A n) (hl : l < n)
    (ha : τ+l ≤ a) (hd : d ≤ τ+((l:ℝ)+1)) (had : a ≤ d) :
    Cross (c+b*l) b A (cut (slices (blocks w τ n) B) l (l+1))
      (π a) (π d) (g d-g a) := by
  have hc (u) (hu : u ∈ Icc a d) :=
    band_at hb (hx u hu) (v := l) (by rw [abs_le]; constructor <;> linarith [hu.1,hu.2]) hS
  have he := band_at hb (hx d (right_mem_Icc.mpr had)) (v := (l:ℝ)+1)
    (by rw [abs_le]; constructor <;> linarith) hS
  rw [singleton hl]
  refine ⟨(hc _ (left_mem_Icc.mpr had)).1,by simpa [mul_add,add_assoc] using he.1,?_⟩
  simp only [tube_cons,tube_nil,List.append_nil]
  rw [BoxBounds.consistent hw (ha.trans (had.trans hd)) _ B (hB l hl)]
  exact (h.localize hw hs had hc).mono (read_sublist hw ha had hd _)

end
end KPZ.FreeWindow
