module

public import KPZ.Spatial.Basic
public import KPZ.Spatial.Capture

@[expose] public section

namespace KPZ.Spatial

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open Drift Intrinsic
variable {σ : LineLaw} {ν : FieldLaw} {τ : Time} {ι : Type} [Fintype ι]
open Calibration Interpolation Fields
variable {s : ℝ≥0} {w K u A q H R a b x y z : ℝ} {i j : ℤ}

def sites (w : ℝ) (τ : Time) (R a b : ℝ) : Box :=
  Finset.Icc ⌈w*(a-R*canonicalWidth τ)⌉ ⌊w*(b+R*canonicalWidth τ)⌋

theorem mem_sites (hw : 0 < w) :
    i ∈ sites w τ R a b ↔ (i:ℝ)/w ∈ enlarged τ R a b := by
  rw [sites,Finset.mem_Icc,Int.ceil_le,Int.le_floor,enlarged,mem_Icc,
    div_le_iff₀ hw,le_div_iff₀ hw,mul_comm w,mul_comm w]

omit [Fintype ι] in
theorem Separated.sites {a b : ι → ℝ} (h : Separated τ R a b) (hw : 0 < w) :
    Pairwise fun i j => Disjoint (sites w τ R (a i) (b i)) (sites w τ R (a j) (b j)) := by
  intro i j hij
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp (h hij) ((mem_sites hw).mp hi) ((mem_sites hw).mp hj)

structure Size (w K : ℝ) (τ : Time) (s : ℝ≥0) : Prop where
  pos : 0 < w
  factor : 1 ≤ K
  lower : w*canonicalWidth τ ≤ K*spatialWidth s
  upper : spatialWidth s ≤ K*(w*canonicalWidth τ)
  large : 4 ≤ spatialWidth s

theorem Size.inside (h : Size w K τ s) (hR : K*(H+1) ≤ R) (hH : 0 ≤ H)
    (hz : z ∈ Icc a b) (hi : |(i:ℝ)-⌊w*z⌋| ≤ H*spatialWidth s) :
    i ∈ sites w τ R a b := by
  have hw := h.pos
  have ha : |(i:ℝ)-w*z| ≤ (H+1)*spatialWidth s := by
    have ht := abs_sub_le (i:ℝ) ⌊w*z⌋ (w*z)
    have hg : |(⌊w*z⌋:ℝ)-w*z| ≤ 1 := Corner.close (.inl rfl)
    linarith only [ht,hg,hi,h.large]
  have hh : |(i:ℝ)-w*z| ≤ w*(R*canonicalWidth τ) := by
    have he := mul_le_mul_of_nonneg_left h.upper (show 0 ≤ H+1 by linarith)
    have he' := mul_le_mul_of_nonneg_right hR (mul_pos hw (canonicalWidth_pos τ)).le
    linarith only [ha,he,he']
  rw [mem_sites hw,enlarged,mem_Icc,le_div_iff₀ hw,div_le_iff₀ hw]
  have hl := mul_le_mul_of_nonneg_left hz.1 hw.le
  have hu := mul_le_mul_of_nonneg_left hz.2 hw.le
  constructor <;> linarith only [hl,hu,abs_le.mp hh]

private theorem Size.center (h : Size w K τ s) (hy : |y-z| ≤ canonicalWidth τ/(4*K)) :
    |w*y-⌊w*z⌋| ≤ spatialWidth s - 1 := by
  have hk := zero_lt_one.trans_le h.factor
  have hw := h.pos
  have hy' : |w*y-w*z| ≤ spatialWidth s / 4 := by
    rw [← mul_sub,abs_mul,abs_of_pos hw]
    apply (mul_le_mul_of_nonneg_left hy hw.le).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [h.lower]
  have hx : |w*z-⌊w*z⌋| ≤ 1 := by rw [abs_sub_comm]; exact Corner.close (.inl rfl)
  linarith only [h.large,hx,hy',abs_sub_le (w*y) (w*z) ⌊w*z⌋]

theorem Size.corners (h : Size w K τ s)
    (hy : |y-z| ≤ canonicalWidth τ/(4*K)) (hx : |x-y| ≤ A*canonicalWidth τ)
    (hA : 0 ≤ A) (hi : Corner (w*y) i) (hj : Corner (w*x) j) :
    |(i:ℝ)-⌊w*z⌋| ≤ spatialWidth s ∧
      |(j:ℝ)-⌊w*z⌋| ≤ (A*K+1)*spatialWidth s := by
  have hh := h.center hy
  have hx' : |w*x-w*y| ≤ A*(K*spatialWidth s) := by
    rw [← mul_sub,abs_mul,abs_of_pos h.pos]
    linarith only [mul_le_mul_of_nonneg_left hx h.pos.le,mul_le_mul_of_nonneg_left h.lower hA]
  constructor
  · linarith only [abs_sub_le (i:ℝ) (w*y) ⌊w*z⌋,hi.close,hh]
  · linarith only [abs_sub_le (j:ℝ) (w*x) ⌊w*z⌋,hj.close,
      abs_sub_le (w*x) (w*y) ⌊w*z⌋,hx',hh]

end
end KPZ.Spatial
