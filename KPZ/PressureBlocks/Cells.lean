module

public import KPZ.PressureBlocks.Weight
public import KPZ.TiltDual

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Witness Real
open scoped Witness

def cell (w i : ℤ) : Set ℤ := Set.Ico (i*w) ((i+1)*w)

def bill (θ : ℝ) (i j : ℤ) := factor (θ*((j:ℝ)-i+1))

def RowBound (n : ℕ) (w : ℤ) (z θ b : ℝ) :=
  ∀ (D : Box) (i : ℤ),
    (∑' j : ℤ, bill θ i j * meanFixed D n z (cell w i) (cell w j)) ≤ factor b

def value (w : ℤ) (z p : ℝ) (i : ℤ) (r : Rows) :=
  ⨆ x ∈ cell w i, factor (z*tiltBest p r.flatten x)

variable {w i j x y : ℤ} {n m : ℕ} {z p θ b : ℝ} {r t : Rows} {D : Box}

theorem cell_index (hw : 0 < w) (x : ℤ) : x ∈ cell w (x/w) :=
  ⟨Int.ediv_mul_le _ hw.ne',Int.lt_ediv_add_one_mul_self x hw⟩

theorem cell_zero (hw : 0 < w) : 0 ∈ cell w 0 := by simp [cell,hw]

theorem cell_move (hx : x ∈ cell w i) (hy : y ∈ cell w j) :
    (y:ℝ)-x ≤ w*((j:ℝ)-i+1) := by
  have h₁ : (i:ℝ)*w ≤ x := by exact_mod_cast hx.1
  have h₂ : (y:ℝ) < (j+1:ℝ)*w := by exact_mod_cast hy.2
  linarith

theorem value_entry (hx : x ∈ cell w i) :
    factor (z*tiltBest p r.flatten x) ≤ value w z p i r :=
  le_iSup_of_le x (le_iSup_of_le hx le_rfl)

theorem value_nil (w : ℤ) (z p : ℝ) (i : ℤ) : value w z p i [] ≤ 1 := by
  apply iSup_le
  intro x
  apply iSup_le
  intro _
  simp [tiltBest,evolve]

theorem value_step (hw : 0 < w) (hz : 0 ≤ z) (hp : 0 ≤ p) (i : ℤ) (r t : Rows) :
    value w z p i (r++t) ≤
      ∑' j : ℤ, factor (z*speed*r.length) * bill (z*p*w) i j *
        fixed z (cell w i) (cell w j) r * value w z p j t := by
  apply iSup_le
  intro x
  apply iSup_le
  intro hx
  obtain ⟨u,hu,he⟩ := tiltBest_attained p (r++t).flatten x
  rw [List.flatten_append] at hu
  obtain ⟨a,b,rfl,ha,hb⟩ := hu.split
  let j := endpoint x a / w
  have hy : endpoint x a ∈ cell w j := cell_index hw _
  have hv := leg_fixed z hx hy (r := r) (k := score a) ⟨a,ha,rfl,le_rfl⟩
  have hv' := value_entry (z := z) (p := p) (r := t) hy
  apply le_trans _ (le_tsum _ j)
  refine le_trans ?_ (mul_le_mul' (mul_le_mul_right hv _) hv')
  rw [he,tiltScore_append,gain,bill,← factor_add,← factor_add,← factor_add]
  apply factor_mono
  have hh := cell_move hx hy
  rw [endpoint_disp,Int.cast_add] at hh
  rw [tiltScore]
  linarith only [mul_le_mul_of_nonneg_left (hb.le_tiltBest p) hz,
    mul_le_mul_of_nonneg_left hh (mul_nonneg hz hp)]

theorem RowBound.step (h : RowBound n w z (z*p*w) b)
    (hw : 0 < w) (hz : 0 ≤ z) (hp : 0 ≤ p) (i : ℤ) {A : ℝ≥0∞}
    (ht : ∀ j, (∫⁻ t, value w z p j t ∂law D m) ≤ A) :
    (∫⁻ r, value w z p i r ∂law D (n+m)) ≤ factor (z*speed*n+b)*A := by
  let e := factor (z*speed*n)
  let F (j : ℤ) (r : Rows) := bill (z*p*w) i j * fixed z (cell w i) (cell w j) r
  rw [law,← (append_ticks _ n m).lintegral_comp (f := value w z p i) .of_discrete,
    lintegral_prod _ Measurable.of_discrete.aemeasurable]
  apply le_trans (b := ∫⁻ r, e * (∑' j, F j r) * A ∂law D n)
  · apply lintegral_mono_ae
    filter_upwards [ticks_length (historyLaw D 1) n] with r hr
    apply le_trans (b := ∫⁻ t, ∑' j, e * F j r * value w z p j t ∂law D m)
    · apply lintegral_mono
      intro t
      have hh := value_step hw hz hp i r t
      rw [hr] at hh
      simp only [F,← mul_assoc]
      exact hh
    rw [lintegral_tsum (fun _ => Measurable.of_discrete.aemeasurable),
      ← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
    apply tsum_le_tsum
    intro j
    dsimp only
    rw [lintegral_const_mul _ Measurable.of_discrete]
    exact mul_le_mul_right (ht j) _
  rw [lintegral_mul_const _ Measurable.of_discrete,lintegral_const_mul _ Measurable.of_discrete,
    lintegral_tsum (fun _ => Measurable.of_discrete.aemeasurable),factor_add]
  simp_rw [F,lintegral_const_mul _ Measurable.of_discrete]
  exact mul_le_mul_left (mul_le_mul_right (h D i) _) _

theorem RowBound.iterate (h : RowBound n w z (z*p*w) b) (hw : 0 < w)
    (hz : 0 ≤ z) (hp : 0 ≤ p) (D : Box) (k : ℕ) (i : ℤ) :
    (∫⁻ r, value w z p i r ∂law D (k*n)) ≤ factor ((k:ℝ)*(z*speed*n+b)) := by
  induction k generalizing i with
  | zero =>
    rw [Nat.zero_mul,law,ticks_zero,lintegral_dirac,Nat.cast_zero,zero_mul,factor_zero]
    exact value_nil _ _ _ _
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm,Nat.cast_succ,add_comm (k:ℝ),add_mul,one_mul,factor_add]
    exact h.step hw hz hp i ih

end
end KPZ.PressureBlocks
