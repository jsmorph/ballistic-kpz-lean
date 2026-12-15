module

public import KPZ.PressureBlocks.Offers
public import KPZ.Barrier.Open
import KPZ.FreeTail

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Real Fields PressureBlocks Intervals
noncomputable section

variable {n : ℕ} {t : ℝ≥0} {r s k q R : ℝ} {x y : ℤ} {U : Set ℤ} {S : Box}

private theorem saving_start (x : ℤ) (hs : 0 ≤ s) :
    (clocks t).real (offers t {x} Set.univ (-s)) ≤
      exp (-(s^2) / (8*speed^2*(t+s))) := by
  rw [offers_symmetry (translation (-x)),Set.image_singleton,
    show (translation (-x)).site x = 0 from add_neg_cancel _]
  apply le_trans (b := (clocks t).real {ξ | speed*t + s ≤ seed 0 ξ})
  · apply real_mono_ae
    filter_upwards [finite_depth t] with ω hd h
    obtain ⟨x',hx,y,_,D,k,⟨p,hl,_,he⟩,hk⟩ := h
    have : x' = 0 := hx
    subst x'
    have hh := Nat.cast_le (α := ℝ) |>.mpr (he.trans (hl.le_best.trans ((hd 0).le_seed D)))
    change speed*t + s ≤ (seed 0 ω : ℝ)
    linarith
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (free_upper t hs)).trans
    (ENNReal.toReal_ofReal (exp_pos _).le).le

def savingEvent (t : ℝ≥0) (x y : ℤ) (s : ℝ) :=
  offers t {x} Set.univ (-s) ∪ offers t Set.univ {y} (-s)

private theorem saving_event (x y : ℤ) (hs : 0 ≤ s) :
    (clocks t).real (savingEvent t x y s) ≤ 4 * exp (-(s^2) / (8*speed^2*(t+s))) := by
  let F (z : ℤ) := offers t {z} Set.univ (-s)
  have h : offers t Set.univ {y} (-s) ⊆ reverse ⁻¹' (F (y-1) ∪ F y ∪ F (y+1)) := by
    rintro ω ⟨w,hw,y',hy,ho⟩
    have : y' = y := hy
    subst y'
    rcases offers_reverse ho with (h'|h')|h'
    · exact Or.inl (Or.inl ⟨_,rfl,w,hw,h'⟩)
    · exact Or.inl (Or.inr ⟨_,rfl,w,hw,h'⟩)
    exact Or.inr ⟨_,rfl,w,hw,h'⟩
  refine (measureReal_union_le _ _).trans
    ((add_le_add (saving_start x hs) (measureReal_mono h (measure_ne_top _ _))).trans ?_)
  have hf (z) : MeasurableSet (F z) := offers_measurable _ _ _ _
  rw [(reverse_clocks t).measureReal_preimage (((hf _).union (hf _)).union (hf _)).nullMeasurableSet]
  have hb (z) : (clocks t).real (F z) ≤ exp (-(s^2) / (8*speed^2*(t+s))) := saving_start z hs
  linarith [measureReal_union_le (μ := clocks t) (F (y-1)) (F y),
    measureReal_union_le (μ := clocks t) (F (y-1) ∪ F y) (F (y+1)),hb (y-1),hb y,hb (y+1)]

def savings (n : ℕ) (x y : ℤ) (s : ℝ) : Set (Sample n) :=
  ⋃ i ∈ Finset.range (n+1), ⋃ j ∈ Finset.range (n+1),
    {ω | i ≤ j ∧ slab i j ω ∈ savingEvent (j-i:ℕ) x y s}

private theorem exponent_bound (hn : (t:ℝ) ≤ n) (hk : 1 ≤ k) (hr : 0 < r)
    (h : (n:ℝ) ≤ k*r^2) (hs : k*r ≤ n) :
    -((5000*k*r)^2) / (8*speed^2*(t+5000*k*r)) ≤ -(2*k) := by
  have hv := speed_pos
  have hk' := zero_lt_one.trans_le hk
  rw [neg_div,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  have h₁ : speed^2 ≤ (10:ℝ)^2 := pow_le_pow_left₀ hv.le speed_ten _
  have h₂ : (t:ℝ)+5000*k*r ≤ 5001*n := by linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 8)) h₂
    (by positivity) (by positivity)) (show 0 ≤ 2*k by positivity)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left h hk'.le,
    mul_nonneg hk'.le (Nat.cast_nonneg (α := ℝ) n)]

theorem savings_bound (x y : ℤ) (hk : 1 ≤ k) (hr : 0 < r) (h : (n:ℝ) ≤ k*r^2)
    (hs : k*r ≤ n) :
    (grid 1 n).real (savings n x y (5000*k*r)) ≤ (n+1:ℝ)^2 * (4 * exp (-(2*k))) := by
  let I := Finset.range (n+1)
  let F (i j : ℕ) := {ω : Sample n | i ≤ j ∧ slab i j ω ∈ savingEvent (j-i:ℕ) x y (5000*k*r)}
  have hk' := zero_lt_one.trans_le hk
  have h₁ (i j : ℕ) (hj : j ∈ I) : (grid 1 n).real (F i j) ≤ 4 * exp (-(2*k)) := by
    by_cases hij : i ≤ j
    · have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hf : F i j ⊆ slab i j ⁻¹' savingEvent (j-i:ℕ) x y (5000*k*r) := fun _ hw => hw.2
      refine (measureReal_mono hf (measure_ne_top _ _)).trans ?_
      exact ((pull_bound (slab_law hij hj') _).trans (saving_event x y (by positivity))).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (exponent_bound (by rw [NNReal.coe_natCast]; exact_mod_cast (Nat.sub_le j i).trans hj')
            hk hr h hs)) (by norm_num))
    rw [show F i j = ∅ from Set.eq_empty_of_forall_notMem fun _ hw => hij hw.1,measureReal_empty]
    positivity
  have h₂ (i : ℕ) : (grid 1 n).real (⋃ j ∈ I, F i j) ≤ (n+1:ℝ)*(4 * exp (-(2*k))) := by
    apply (measureReal_biUnion_finset_le _ _).trans
    exact (Finset.sum_le_sum (h₁ i)).trans (by simp [I])
  unfold savings
  apply (measureReal_biUnion_finset_le _ _).trans
  refine (Finset.sum_le_sum (fun i _ => h₂ i)).trans ?_
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

end
end KPZ.Barrier
