module

public import KPZ.Sharp.Transit.Differences
public import KPZ.Sharp.Transit.Cross

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}
  {A B H δ : ℝ}

def test (hg : FrameAt g c) (u : Fin g.rows) (A B : ℝ) (ω : Inputs) :=
  toll c u false A B ω+toll c u true A B (later c 19936 ω)+mismatch hg u ω

def failed (hg : FrameAt g c) (u : Fin g.rows) (A B H : ℝ) (ω : Inputs) :=
  H ≤ test hg u A B ω

def testBound (g : Grid) := tollBound g+tollBound g+mismatchBound

theorem test_small (hg : FrameAt g c) (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : mean g c A B ≤ 1)
    (u : Fin g.rows) :
    Small c.Λ (test hg u A B) (testBound g) :=
  ((toll_small hg ha hb hm u false).add (small_later (toll_small hg ha hb hm u true) 19936)).add
    (mismatch_small hg u)

theorem failed_measurable (hg : FrameAt g c) (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : mean g c A B ≤ 1)
    (u : Fin g.rows) (H : ℝ) : Measurable (failed hg u A B H) :=
  measurableSet_setOfPred.mp (measurableSet_le measurable_const (test_small hg ha hb hm u).meas)

theorem failed_uses (hg : FrameAt g c) (u : Fin g.rows) (A B H : ℝ) :
    Uses (Choice.ends c) (failed hg u A B H) := by
  intro ω η he
  have ht := first_end (toll_uses hg u false A B) ω η he
  have hu := slot_or_end (toll_uses hg u true A B) (i := 19936) (by decide) ω η he
  dsimp only at hu
  rw [failed,failed,test,test,ht,hu,mismatch_uses hg u ω η he]

theorem failed_prob (hg : FrameAt g c) (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : mean g c A B ≤ 1)
    (u : Fin g.rows) (hh : 0 < H) (ht : testBound g ≤ H*δ) :
    (inputs c.Λ).real {ω | failed hg u A B H ω} ≤ δ := by
  have hf (ω : Inputs) : 0 ≤ test hg u A B ω :=
    add_nonneg (add_nonneg (toll_nonneg _ _ _ _ _ _) (toll_nonneg _ _ _ _ _ _))
      (mismatch_nonneg _ _ _)
  have hk := test_small hg ha hb hm u
  apply (mul_le_mul_iff_right₀ hh).mp
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf) hk.int H).trans
    ((Choice.upper_small hk).bound.trans ht)

theorem passed (hg : FrameAt g c) (ha : H ≤ A) (h : ¬ failed hg u A B H ω) :
    Clear c u false A B H ω ∧ Clear c u true A B H (later c 19936 ω) ∧
      mismatch hg u ω ≤ H := by
  have ht := lt_of_not_ge h
  unfold test at ht
  refine ⟨⟨ha,?_⟩,⟨ha,?_⟩,?_⟩ <;> linarith only [ht,toll_nonneg c u false A B ω,
    toll_nonneg c u true A B (later c 19936 ω),mismatch_nonneg hg u ω]

theorem threshold (g : Grid) (hδ : 0 < δ) : ∃ H > (0:ℝ), testBound g ≤ H*δ :=
  ⟨max 1 (testBound g/δ),zero_lt_one.trans_le (le_max_left _ _),
    (div_le_iff₀ hδ).mp (le_max_right _ _)⟩

end
end KPZ.Sharp.Transit
