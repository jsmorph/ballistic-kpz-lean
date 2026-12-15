module

public import KPZ.Superlinear.Gain

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

namespace Linear

variable (F : Linear α) {δ c : ℝ} {d D : ℤ}

theorem connection (hd : 0 < d) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hc : c ≤ 1) (hb : F.D*c^α ≤ ε*(1/24)) (hδ : 0 < δ) :
    ∀ᶠ i in F.l, ∀ H : ℕ, δ*2^i ≤ (H:ℝ) → H ≤ c*2^i →
      (clocks H).real (denied H (F.low i) (amplitude α i) (d*step α i)) ≤ 3*ε := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  filter_upwards [F.step_bounds (show 0 < 1/(8*d:ℝ) by positivity),
    F.jump hd (by norm_num) hε hε' hc hb hδ] with i hw hj H hH hH'
  have ht := hj H _ hH hH' hw.1 hw.2.1
  rw [denied,probReal_compl_eq_one_sub (offer_measurable _ _ _ _),sub_le_comm]
  apply ht.trans (measureReal_mono _ (measure_ne_top _ _))
  rintro ω ⟨B,k,hk,hs⟩
  refine ⟨B,k,hk,hs.trans_le ?_⟩
  rw [Int.cast_mul]
  have h := mul_le_mul_of_nonneg_left hw.2.2 hd'.le
  rw [← mul_assoc,show (d:ℝ)*(1-1/(8*d)) = (d:ℝ)-1/8 by field_simp] at h
  linarith only [h]

theorem connections (hD : 0 < D) (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ i in F.l, ∃ H : ℕ, H ≤ duration i ∧
      (∑ j : Fin k, (clocks H).real
        (denied H (F.low i) (amplitude α i) (multiple D j * step α i))) ≤ ε := by
  let r := min 1 (ε/(3*(k+1)))
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hr' : r ≤ 1 := min_le_left _ _
  have hk : (k:ℝ)*(3*r) ≤ ε := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ)<3*(k+1))).mp
      (show r ≤ ε/(3*(k+1)) from min_le_right _ _)
    linarith only [h,hr]
  obtain ⟨c,hc,hc',hb⟩ := small_time F.toSetup (show 0 < r*(1/24) by positivity)
  obtain ⟨δ,hδ,ht⟩ := times 0 hc
  have hh : ∀ᶠ i in F.l, ∀ j : Fin k, ∀ H : ℕ, δ*2^i ≤ (H:ℝ) → H ≤ c*2^i →
      (clocks H).real (denied H (F.low i) (amplitude α i) (multiple D j * step α i)) ≤ 3*r :=
    eventually_all.mpr fun j => F.connection (multiple_pos hD j) hr hr' hc' hb hδ
  filter_upwards [F.eventually ht,hh] with i ht hh
  obtain ⟨H,hH,hH'⟩ := ht
  have he : (H:ℝ) ≤ c*2^i := (Nat.cast_le.mpr (by omega : H ≤ H+0*H+H)).trans hH'
  have hu : (H:ℝ) ≤ duration i := by
    rw [cast_duration]
    exact he.trans (mul_le_of_le_one_left (by positivity) hc')
  refine ⟨H,Nat.cast_le.mp hu,?_⟩
  apply (Finset.sum_le_sum (fun j _ => hh j H hH he)).trans
  simpa using hk

include F in
theorem impossible : False := by
  obtain ⟨J,hs⟩ := F.savings
  obtain ⟨ε,hε,he⟩ := F.deficit J
  obtain ⟨k,D,hD,h⟩ := hs _ (half_pos hε)
  have := F.ne
  obtain ⟨i,he,h,H,hH,hc⟩ := (he.and (h.and (F.connections hD k (half_pos hε)))).exists
  have hu := (he H hH).trans (failure_bound _ _ _ _ (fun j : Fin k => multiple D j * step α i))
  exact (lt_irrefl ε) (hu.trans_lt ((add_lt_add_of_lt_of_le h hc).trans_eq (add_halves ε)))

end Linear

end
end KPZ.Superlinear
