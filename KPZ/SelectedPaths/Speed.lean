module

public import KPZ.SelectedPaths.Passage
public import KPZ.Hull.Roads
public import KPZ.Strip

@[expose] public section

namespace KPZ.SelectedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω : Inputs} {u M a ε δ H p K : ℝ}
  {U : Ultrafilter ℕ} {C : ℕ → Setup}

theorem near_sup (hs : Spacing J P)
    (hm : ∀ x ∈ attainable (U:Filter ℕ) C P, |x.1| ≤ M)
    (hd : 0 < δ) (hd' : δ ≤ 1/16) :
    ∃ v u a : ℝ, v ≤ M ∧ 0 ≤ u ∧ u ≤ v ∧ v-u ≤ δ/4 ∧
      (∀ x ∈ attainable (U:Filter ℕ) C P, |x.1| ≤ v) ∧
      (u,a) ∈ attainable (U:Filter ℕ) C P ∧ Realize.Interior (U:Filter ℕ) C P u := by
  let S := attainable (U:Filter ℕ) C P
  let V := Prod.fst '' S
  have hv : 100002 ≤ (1-1/2:ℝ)*J := by
    linarith only [show (400000:ℝ) ≤ J by exact_mod_cast hs.large]
  have h₁ : ((1/2:ℝ),roadBudget P) ∈ S := road _ _ hs hv (by norm_num)
  have h₀ : ((0:ℝ),roadBudget P) ∈ S := road _ _ hs hv (by norm_num)
  have hv₁ : (1/2:ℝ) ∈ V := ⟨_,h₁,rfl⟩
  let v := sSup V
  have hu : M ∈ upperBounds V := by
    rintro _ ⟨x,hx,rfl⟩
    exact (le_abs_self _).trans (hm x hx)
  have hb : BddAbove V := ⟨M,hu⟩
  have hne : V.Nonempty := ⟨_,hv₁⟩
  have hv₂ : 1/2 ≤ v := le_csSup hb hv₁
  obtain ⟨_,⟨⟨x,y⟩,hx,rfl⟩,hx'⟩ := exists_lt_of_lt_csSup hne (show v-δ/8 < v by linarith)
  change v-δ/8 < x at hx'
  have hx₁ : x ≤ v := le_csSup hb ⟨_,hx,rfl⟩
  let u := x-δ/8
  have hx₂ : 0 < u := by unfold u; linarith
  have hx₃ : u < x := sub_lt_self _ (by positivity)
  have hx₄ : 0 < x := hx₂.trans hx₃
  have hu' := Hull.convex (U:Filter ℕ) C P hx h₀ (div_nonneg hx₂.le hx₄.le)
    (sub_nonneg.mpr (div_le_one_of_le₀ hx₃.le hx₄.le)) (by ring)
  change (u/x*x+(1-u/x)*0,u/x*y+(1-u/x)*roadBudget P) ∈ _ at hu'
  rw [div_mul_cancel₀ _ hx₄.ne',mul_zero,add_zero] at hu'
  refine ⟨v,u,_,csSup_le hne hu,hx₂.le,hx₃.le.trans hx₁,by unfold u; linarith,?_,hu',
    ⟨_,hx,by rw [abs_of_pos hx₂]; exact hx₃⟩⟩
  rintro ⟨w,t⟩ hw
  rw [abs_le]
  exact ⟨neg_le.mp (le_csSup hb ⟨_,Hull.reflect hw,rfl⟩),le_csSup hb ⟨_,hw,rfl⟩⟩

def bins (δ : ℝ) := band 0 (2/δ)

theorem bin {v : Vertex} (hv : v ∈ box c ((T:ℝ)/2)) (hu : 0 ≤ u) (hu' : u ≤ 2)
    (hd : 0 < δ) (hd' : δ ≤ 1/16) (ht : 0 < T) :
    ∃ k ∈ bins δ, (k:ℝ)*(δ*T) ≤ offset c u v ∧ offset c u v ≤ k*(δ*T)+δ*T := by
  have hs : |u*time c v| ≤ 2*((T:ℝ)/2) := by
    rw [abs_mul,abs_of_nonneg hu]
    exact mul_le_mul hu' hv.1 (abs_nonneg _) (by norm_num)
  have he : |offset c u v| ≤ (T:ℝ)/2 + 2*(T/2) := (abs_sub _ _).trans (add_le_add hv.2 hs)
  let k := ⌊offset c u v/(δ*T)⌋
  have hh : 0 < δ*T := by positivity
  have hl : (k:ℝ)*(δ*T) ≤ offset c u v := (le_div_iff₀ hh).mp (Int.floor_le _)
  have hr : offset c u v < (k+1:ℝ)*(δ*T) := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
  refine ⟨k,?_,hl,by linarith only [hr]⟩
  rw [bins,mem_band,sub_zero,le_div_iff₀ hd]
  apply le_of_mul_le_mul_right _ ((Nat.cast_pos (α := ℝ)).mpr ht)
  rw [mul_assoc,← abs_of_pos hh,← abs_mul,abs_le]
  constructor <;> linarith only [abs_le.mp he,hl,hr,mul_le_mul_of_nonneg_right hd'
    (Nat.cast_nonneg T),Nat.cast_nonneg (α := ℝ) T]

theorem bin_room {k : ℤ} (hk : k ∈ bins δ) (hd : 0 < δ) (hd' : δ ≤ 1/16) (T : ℕ) :
    |(k:ℝ)*(δ*T)+3*(δ*T)| ≤ 3*T ∧ |(k:ℝ)*(δ*T)+8*(δ*T)| ≤ 3*T := by
  rw [bins,mem_band,sub_zero,le_div_iff₀ hd] at hk
  have h := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) T)
  rw [mul_assoc,← abs_of_nonneg (mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) T)),← abs_mul] at h
  have hh := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) T)
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [abs_le.mp h,hh,mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) T)]

end
end KPZ.SelectedPaths
