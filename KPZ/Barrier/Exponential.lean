module

public import KPZ.Barrier.Long
public import KPZ.ShapeSeparation

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Real Fields PressureBlocks
noncomputable section

variable {n : ℕ} {t : ℝ≥0} {r s k q R : ℝ} {x y : ℤ} {U : Set ℤ} {S : Box}

/-- Signed barriers on the integer time grid, for all real deviation parameters. -/
theorem signed_exponential (hq : 0 ≤ q) (hq' : q < 1) (hR : 0 ≤ R) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, (n:ℝ)^(45/100:ℝ) ≤ r →
      ∀ (S : Box) (U : Set ℤ), S.Nonempty → S ⊆ band 0 (R*n) →
      (grid 1 n).real {ω | ¬Passage ω S U r} ≤ q →
      ∀ k : ℝ, 1 ≤ k → (grid 1 n).real {ω | C*k*r < cost S U ω} ≤ C*exp (-c*k) := by
  obtain ⟨B,hB,hb⟩ := passage_stretched quarter_loss
  obtain ⟨d,hd,hp⟩ := choose_pair hR quarter_loss hq'
  let C := B + 10004 + 6*(2*R+1)
  let c := (1-q)/8
  have hc : 0 < c := by unfold c; linarith
  have hc' : c ≤ 1 := by unfold c; linarith
  have hC : 10004 ≤ C := by unfold C; linarith
  have hC' : B ≤ C := by unfold C; linarith
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^(0.105:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.105)).comp tendsto_natCast_atTop_atTop
  refine ⟨C,c,by linarith,hc,?_⟩
  filter_upwards [hb q hq hq' (45/100) (by norm_num),hp,long_bound hR,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R,
    eventually_ge_atTop 1,hT.eventually (eventually_gt_atTop (1/d))]
    with n hb hp hl hn hn' h₀ r hr S U hS hs hf k hk
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hr' := zero_lt_one.trans_le ((one_le_rpow hn₁ (by norm_num)).trans hr)
  have hk' := zero_lt_one.trans_le hk
  have hmono {a : ℝ} (h : a ≤ C) : a*k*r ≤ C*k*r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hk'.le) hr'.le
  rcases le_or_gt k ((n:ℝ)^(0.105:ℝ)) with h|h
  · have ht := hb r hr S U hS (band_le_square hn hs) hf k hk
    refine le_trans ?_ (ht.trans ?_)
    · exact measureReal_mono (fun ω hw =>
        (hmono hC').trans_lt ((show C*k*r < cost S U ω from hw).trans_le (le_abs_self _)))
        (measure_ne_top _ _)
    have he : barrierError (45/100) n ≤ exp (-c*k) := by
      unfold barrierError
      rw [neg_mul]
      exact exp_monotone (neg_le_neg ((mul_le_of_le_one_left hk'.le hc').trans
        (h.trans (rpow_le_rpow_of_exponent_le hn₁ (by norm_num)))))
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3))).trans ?_
    change exp (-c*k) + 3*exp (-c*k) ≤ _
    linarith only [mul_le_mul_of_nonneg_right (by linarith : 4 ≤ C) (exp_pos (-c*k)).le]
  rcases le_or_gt (k*r) (n:ℝ) with ht|ht
  · have hd' := (div_lt_iff₀' hd).mp (h₀.trans h)
    have hr₀ : r < d*n := by
      linarith only [mul_lt_mul_of_pos_right hd' hr',mul_le_mul_of_nonneg_left ht hd.le]
    obtain ⟨x,hx,y,hy,hxy,hcost⟩ := hp r hr₀ S U hs hf
    refine le_trans ?_ ((hl r k hr h.le ht S U hs x hx y hy hxy hcost).trans ?_)
    · exact measureReal_mono (fun ω hw => (hmono hC).trans_lt hw) (measure_ne_top _ _)
    exact mul_le_mul (by unfold C; linarith)
      (exp_le_exp.mpr (by linarith [mul_le_of_le_one_left hk'.le hc'])) (exp_pos _).le
      (by linarith)
  have hu : speed*n ≤ C*k*r :=
    calc
      _ ≤ C*n := mul_le_mul_of_nonneg_right (speed_ten.trans (by linarith)) (by positivity)
      _ ≤ C*(k*r) := mul_le_mul_of_nonneg_left ht.le (by linarith)
      _ = _ := (mul_assoc _ _ _).symm
  rw [show {ω : Sample n | C*k*r < cost S U ω} = ∅ from
    Set.eq_empty_of_forall_notMem fun ω hw => (not_lt_of_ge ((capped_upper _ _).trans hu)) hw,
    measureReal_empty]
  exact mul_nonneg (by linarith) (exp_pos _).le

theorem endpoint_exponential :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, (n:ℝ)^(45/100:ℝ) ≤ r →
      ∀ x : ℤ, |(x:ℝ)| ≤ n → (grid 1 n).real {ω | ¬Passage ω {0} {x} r} ≤ 3/4 →
      ∀ k : ℝ, 1 ≤ k → (grid 1 n).real {ω | C*k*r < cost {0} {x} ω} ≤ C*exp (-c*k) := by
  obtain ⟨C,c,hC,hc,ht⟩ := signed_exponential (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
    (show (0:ℝ) ≤ 0 from le_rfl)
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [ht] with n ht r hr x _ hx
  simpa only [Finset.coe_singleton] using
    ht r hr {0} {x} (Finset.singleton_nonempty _) (by simp) (by simpa using hx)

end
end KPZ.Barrier
