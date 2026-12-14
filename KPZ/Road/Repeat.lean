module

public import KPZ.Road.Piece

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

variable {f : Frame}

theorem Frame.wind (h : f.slope * f.layers = f.drift) (i k : ℤ) :
    f.slope * ((i+k*f.layers:ℤ):ℝ) = f.slope*i + k*f.drift := by
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_add,mul_left_comm f.slope (k:ℝ),h]

theorem Frame.near_period (h : f.slope * f.layers = f.drift) (i k : ℤ) (p : Point) :
    f.Near (i+k*f.layers) (p+k • f.period) ↔ f.Near i p := by
  rw [Near,Near,Frame.wind h]
  simp only [period,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  simp only [zsmul_eq_mul,Int.cast_id,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    add_sub_add_right_eq_sub]

theorem Frame.support_period (h : f.slope * f.layers = f.drift) (i k : ℤ) (p : Point) :
    f.Support (i+k*f.layers) (p+k • f.period) ↔ f.Support i p := by
  rw [Support,add_right_comm i _ 1,Frame.near_period h,Frame.near_period h]
  rfl

theorem layer_decompose (hf : 0 < f.layers) (j : ℤ) :
    ∃ i k : ℤ, 0 ≤ i ∧ i < f.layers ∧ j = i+k*f.layers := by
  have hp : 0 < (f.layers:ℤ) := by positivity
  exact ⟨_,_,Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp,(Int.emod_add_ediv_mul j _).symm⟩

namespace Piece

variable (p : Piece f 0 f.layers) (hf : 0 < f.layers)
  (hw : f.slope * f.layers = f.drift)
  (he : ∀ ω, p.site ω f.layers = p.site (shift f.period ω) 0 + f.drift)

def extend (p : Piece f 0 f.layers) (ω : Inputs) (j : ℤ) :=
  p.site (shift ((j / f.layers) • f.period) ω) (j % f.layers) + (j / f.layers)*f.drift

include hf in
theorem extend_shift (ω : Inputs) (i k : ℤ) :
    p.extend ω (i+k*f.layers) = p.extend (shift (k • f.period) ω) i + k*f.drift := by
  have hp : (f.layers:ℤ) ≠ 0 := by positivity
  rw [extend,extend,Int.add_mul_ediv_right _ _ hp,Int.add_mul_emod_self_right,
    add_smul,shift_shift,add_mul,add_assoc]

include hf he in
theorem extend_agree (ω : Inputs) {i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ f.layers) :
    p.extend ω i = p.site ω i := by
  have hp : (f.layers:ℤ) ≠ 0 := by positivity
  rcases hi'.eq_or_lt with rfl|hlt
  · rw [extend,Int.emod_self,Int.ediv_self hp,one_smul,one_mul,he]
  simp only [extend,Int.ediv_eq_zero_of_lt hi hlt,Int.emod_eq_of_lt hi hlt,zero_smul,
    shift_zero,zero_mul,add_zero]

include hf he in
theorem extend_period (ω : Inputs) {i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ f.layers) (k : ℤ) :
    p.extend ω (i+k*f.layers) = p.site (shift (k • f.period) ω) i + k*f.drift := by
  rw [p.extend_shift hf,p.extend_agree hf he _ hi hi']

def periodize (p : Piece f 0 f.layers) (hf : 0 < f.layers)
    (hw : f.slope * f.layers = f.drift)
    (he : ∀ ω, p.site ω f.layers = p.site (shift f.period ω) 0 + f.drift) :
    Rule f where
  site := p.extend
  measurable j := by
    obtain ⟨i,k,hi,hi',rfl⟩ := layer_decompose hf j
    simp only [p.extend_period hf he _ hi hi'.le]
    exact ((p.measurable i hi (by omega)).comp (shift_law 0 _).measurable).add_const _
  steps ω j := by
    obtain ⟨i,k,hi,hi',rfl⟩ := layer_decompose hf j
    rw [add_right_comm i _ 1,p.extend_period hf he _ hi hi'.le,
      p.extend_period hf he _ (show 0 ≤ i+1 by omega) (by omega),add_sub_add_right_eq_sub]
    exact p.steps _ _ hi (by omega)
  tracks ω j := by
    obtain ⟨i,k,hi,hi',rfl⟩ := layer_decompose hf j
    rw [p.extend_period hf he _ hi hi'.le,Int.cast_add,Int.cast_mul,Frame.wind hw,
      add_sub_add_right_eq_sub]
    exact p.tracks _ _ hi (by omega)
  periodic ω j := by simpa using p.extend_shift hf ω j 1
  locality ω ω' j h := by
    obtain ⟨i,k,hi,hi',rfl⟩ := layer_decompose hf j
    have ha := p.locality (shift (k • f.period) ω) (shift (k • f.period) ω') i hi
      (by omega) (fun q hq => by rw [agree_shift]; exact h _ ((Frame.support_period hw i k q).mpr hq))
    rw [add_right_comm i _ 1]
    simp only [p.extend_period hf he _ hi hi'.le,
      p.extend_period hf he _ (show 0 ≤ i+1 by omega) (by omega),ha,and_self]

theorem periodize_mean (Λ : ℕ) :
    (p.periodize hf hw he).mean Λ = p.mean Λ := by
  unfold Rule.mean Piece.mean
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  simp only [Rule.chargeAt,Piece.chargeAt,travel,zero_add,periodize]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [p.extend_agree hf he _ (by omega) (by omega),p.extend_agree hf he _ (by omega) (by omega)]

end Piece

end
end KPZ.Road
