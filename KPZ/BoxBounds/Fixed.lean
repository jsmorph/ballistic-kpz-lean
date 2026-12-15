module

public import KPZ.BoxBounds.Small

@[expose] public section

namespace KPZ.BoxBounds

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields PressureBlocks Barrier
noncomputable section

variable {n : ℕ} {t : ℝ≥0} {r a b A R u : ℝ} {x y : ℤ}

private theorem shift {ω : Sample n}
    (h : Passage (fun i => relabel (Equiv.addRight x) (ω i)) {0} {y-x} r) :
    Passage ω {x} {y} r := by
  obtain ⟨D,P,hp,h₀,h₁,hl⟩ := h
  rw [Set.mem_singleton_iff] at h₀ h₁
  let Q : Track := ⟨fun j => P.site j + x,P.cost⟩
  refine ⟨boxes (Equiv.addRight x) D,Q,⟨?_,?_⟩,by simp [Q,h₀],by simp [Q,h₁],hl⟩
  · exact fun j hj => Finset.mem_map_of_mem _ (hp.1 j hj)
  intro i
  obtain ⟨k,hk,he⟩ := hp.2 i
  refine ⟨k,?_,he⟩
  simpa only [relabel,List.map_map,Equiv.self_comp_symm,List.map_id_fun,id_eq,Q] using hk.shift x

private theorem translate (n : ℕ) (x y : ℤ) (r : ℝ) :
    (grid 1 n).real {ω | r < cost {x} {y} ω} ≤ (grid 1 n).real {ω | r < cost {0} {y-x} ω} := by
  have h : MeasurePreserving (fun ω : Sample n => fun i => relabel (Equiv.addRight x) (ω i))
      (grid 1 n) (grid 1 n) :=
    measurePreserving_pi (fun _ => clocks 1) _ (fun _ => relabel_clocks _ _)
  rw [← h.measureReal_preimage (measurableSet_lt measurable_const
    (cost_measurable {0} {y-x})).nullMeasurableSet]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  refine lt_of_lt_of_le hω (le_csInf
    ⟨_,mul_nonneg speed_pos.le (Nat.cast_nonneg _),Or.inl le_rfl⟩ ?_)
  rintro _ ⟨_,hs|hs⟩
  · exact (capped_upper _ _).trans hs
  exact (shift hs).bound

def Near (r a : ℝ) (n : ℕ) (x y : ℤ) :=
  (n:ℝ) ≤ 2*r ∧ (x = y ∨ r ≤ 4*n ∧ |(y:ℝ)-x| ≤ widthAt r a / 8)

private theorem power_double (h : Scale A r a) (hn : (n:ℝ) ≤ 2*r) :
    (n:ℝ)^(45/100:ℝ) ≤ 2*a := by
  have hr := zero_lt_one.trans_le h.base
  refine (rpow_le_rpow (Nat.cast_nonneg _) hn (by norm_num : (0:ℝ) ≤ 45/100)).trans ?_
  rw [mul_rpow (by norm_num) hr.le]
  exact mul_le_mul (rpow_le_self_of_one_le (by norm_num) (by norm_num)) h.lower
    (by positivity) (by norm_num)

private theorem params (hA : 1 ≤ A) (h : Scale A r a) (hn : 1 ≤ (n:ℝ))
    (hx : Near r a n x y) :
    ∃ b : ℝ, b ≤ 2*a ∧ Scale (4*A) n b ∧ |((y-x:ℤ):ℝ)| ≤ n/2 ∧
      shapeCost n 0 (y-x) ≤ b := by
  have hp := zero_lt_one.trans_le hn
  have hr := zero_lt_one.trans_le h.base
  have ha := h.pos
  rcases hx with ⟨hn',rfl|⟨hu,hx⟩⟩
  · refine ⟨_,power_double h hn',⟨hn,le_rfl,?_⟩,by simp;positivity,?_⟩
    · rw [sqrt_eq_rpow]
      exact (rpow_le_rpow_of_exponent_le hn (by norm_num : (45:ℝ)/100 ≤ 1/2)).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    simp [shapeCost,loss_zero,Real.rpow_nonneg]
  have ht : |(y:ℝ)-x| ≤ n/2 := by linarith only [hu,hx,h.width_le]
  refine ⟨2*a,le_rfl,⟨hn,power_double h hn',?_⟩,by rwa [Int.cast_sub],?_⟩
  · have hq : √r ≤ 2*√(n:ℝ) := by
      simpa [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ)=2 by norm_num]
        using sqrt_le_sqrt hu
    linarith only [h.upper,mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ A)]
  rw [shapeCost,NNReal.coe_natCast,Int.cast_zero,Int.cast_sub,sub_zero,← loss_abs,
    ← le_div_iff₀' hp]
  have hw := width_mem (div_pos ha hr).le
  have hz : |((y:ℝ)-x)/n| ≤ width (a/r) := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    unfold widthAt at hx
    linarith only [hx,mul_le_mul_of_nonneg_right hu hw.1,mul_nonneg hp.le hw.1]
  exact (loss_mono ⟨abs_nonneg _,hz.trans hw.2⟩ hw hz).trans
    ((loss_width_le (div_pos ha hr).le).trans ((div_le_div_iff₀ hr hp).mpr
      (by linarith only [mul_le_mul_of_nonneg_left hn' ha.le])))

theorem single (hA : 1 ≤ A) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∀ a : ℝ, Scale A r a →
      ∀ n : ℕ, ∀ x y : ℤ, Near r a n x y → ∀ u : ℝ, 1 ≤ u →
        r^M * (grid 1 n).real {ω | C*u*a < cost {x} {y} ω} ≤ C*exp (-u) := by
  obtain ⟨K,hK,hk⟩ := fixed (4*A) (3*M)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hk.and (eventually_ge_atTop 1))
  let C := 2*K + speed
  have hCK : 2*K ≤ C := le_add_of_nonneg_right speed_pos.le
  have hC : 1 ≤ C := by linarith
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop ((N:ℝ)^3)] with r hr a ha n x y hxy u hu
  have hr' := zero_lt_one.trans_le ha.base
  have hp := ha.pos
  have hC' := zero_lt_one.trans_le hC
  rcases le_or_gt r ((n:ℝ)^3) with hn|hn
  · have hn' : N ≤ n := Nat.cast_le.mp (le_of_not_gt fun hh =>
      (not_le.mpr (hr.trans_le hn)) (pow_le_pow_left₀ (Nat.cast_nonneg _) hh.le _))
    obtain ⟨hf,h₁⟩ := hN _ hn'
    obtain ⟨b,hb,hs,hx,hq⟩ := params hA ha (by exact_mod_cast h₁) hxy
    have h₂ : K*u*b ≤ C*u*a := by
      linarith only [mul_le_mul_of_nonneg_left hb
        (mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans hu)),
        mul_le_mul_of_nonneg_right hCK (by positivity : 0 ≤ u*a)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show K ≤ C by linarith) (exp_pos _).le)
    refine le_trans ?_ (hf (y-x) b hs hx hq u hu)
    rw [pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ hr'.le hn _) ((translate _ _ _ _).trans
      (measureReal_mono (fun _ h => lt_of_le_of_lt h₂ h) (measure_ne_top _ _)))
      measureReal_nonneg (by positivity)
  have h₃ : (n:ℝ) ≤ a := by
    apply le_of_not_gt
    intro haa
    have he : r ≤ a^3 := by
      refine le_trans ?_ (pow_le_pow_left₀ (rpow_nonneg hr'.le _) ha.lower 3)
      rw [← rpow_mul_natCast hr'.le,← rpow_one r]
      nth_rw 2 [Real.rpow_one]
      exact rpow_le_rpow_of_exponent_le ha.base (by norm_num)
    exact hn.not_ge (he.trans (pow_le_pow_left₀ hp.le haa.le _))
  have h₄ : speed ≤ C*u := le_trans (by unfold C; linarith) (le_mul_of_one_le_right hC'.le hu)
  have he : {ω : Sample n | C*u*a < cost {x} {y} ω} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hw => (not_le.mpr hw)
      ((capped_upper _ _).trans (mul_le_mul h₄ h₃ (Nat.cast_nonneg _) (by positivity)))
  rw [he,measureReal_empty,mul_zero]
  positivity

end

end KPZ.BoxBounds
