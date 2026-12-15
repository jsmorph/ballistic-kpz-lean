module

public import KPZ.BoxBounds.Pairs
public import KPZ.EndpointMoments.Exponential

@[expose] public section

namespace KPZ.BoxBounds

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
open ClockPath Intervals HeightMoments Barrier Barrier.RealTime
noncomputable section

variable {n : ℕ} {a b c s u v : ℝ} {x y : ℤ} {w : ℝ → Slice} {B : Box}


open Comparison.Endpoint

variable {A T D r m u : ℝ}

def value (s : ℝ) (i : Test) (ξ : Timeline) :=
  cost {i.2.1} {i.2.2} (blocks (clocksAt ξ) (s+i.1.1) i.1.2)

/-- A measurable upper bound obtained from finitely many paths and vertical waits. -/
def maximum (T r m s : ℝ) (B : Box) (ξ : Timeline) :=
  (tests T r m B).sup' (tests_nonempty _ _ _ _) (fun i => value s i ξ) + 16*speed

theorem measurable_maximum (T r m : ℝ) (hs : 0 ≤ s) (B : Box) :
    Measurable (maximum T r m s B) := by
  have hm (i : Test) : Measurable (value s i) :=
    (cost_measurable _ _).comp (blocks_law (show 0 ≤ s+i.1.1 by positivity) i.1.2).measurable
  have hh := Finset.measurable_sup' (tests_nonempty T r m B) (f := value s) (fun i _ => hm i)
  convert hh.add_const (16*speed) using 1
  funext ξ
  simp only [maximum,Finset.sup'_apply]

theorem maximum_cap (hr : 1 ≤ r) (T m s : ℝ) (B : Box) (ξ : Timeline) :
    maximum T r m s B ξ ≤ speed*(2*r+16) := by
  have h (i : Test) (hi : i ∈ tests T r m B) : value s i ξ ≤ speed*(2*r) :=
    (capped_upper _ _).trans (mul_le_mul_of_nonneg_left (tests_near hi hr).1 speed_pos.le)
  exact (add_le_add_left ((Finset.sup'_le_iff _ _).mpr h) _).trans_eq (by ring)

theorem maximal_cost (T r m s : ℝ) (B : Box) :
    ∀ᵐ ξ ∂process, AllBound T r m s B (clocksAt ξ) (maximum T r m s B ξ) := by
  filter_upwards [regular_history] with ξ hξ a b x y h
  obtain ⟨i,hi⟩ := tests_nonempty T r m B
  have hv : 16*speed ≤ maximum T r m s B ξ :=
    le_add_of_nonneg_left ((capped_nonneg _ _).trans
      (Finset.le_sup' (fun j => value s j ξ) hi))
  rcases le_or_gt (b-a) 16 with hab|hab
  · apply (Z_le _ h.2.2.2.1 _ _).trans
    linarith only [hv,mul_le_mul_of_nonneg_left hab speed_pos.le]
  obtain ⟨j,n,hj,hi'⟩ := h.inside (by linarith [h.2.2.2.2.2.1]) (by linarith)
  exact (Z_inner hξ hi' x y).trans (add_le_add (Finset.le_sup' (fun j => value s j ξ) hj)
    (by linarith only [speed_pos]))

theorem maximum_tail (D : ℝ) (hA : 1 ≤ A) (hT : 0 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r m s : ℝ), Scale A r m → 0 ≤ s →
      ∀ B : Box, (B.card:ℝ) ≤ D*r → ∀ u : ℝ, 1 ≤ u →
      process.real {ξ | C*u*m < maximum T r m s B ξ} ≤ C*exp (-u) := by
  obtain ⟨K,hK,hk⟩ := single hA 4
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hk.and (eventually_ge_atTop 1))
  have hR' := (hR _ le_rfl).2
  let C := max (speed*(2*R+16)) (max (count T D*K) (K+16*speed))
  have hCK : K+16*speed ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 1 ≤ C := by linarith [speed_pos]
  refine ⟨C,hC,?_⟩
  intro r m s hm hs B hB u hu
  have h₀ := hm.one
  have hr := hm.base
  have hp := zero_lt_one.trans_le hr
  have hq := zero_lt_one.trans_le hK
  have hu' := one_le_mul_of_one_le_of_one_le hu h₀
  have hle : C ≤ C*u*m := by rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith) hu'
  rcases le_total r R with h|h
  · have he : {ξ | C*u*m < maximum T r m s B ξ} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro ξ hξ
      exact (not_le.mpr hξ) ((maximum_cap hr _ _ _ _ ξ).trans
        ((mul_le_mul_of_nonneg_left (by linarith : 2*r+16 ≤ 2*R+16) speed_pos.le).trans
          ((le_max_left _ _).trans hle)))
    rw [he,measureReal_empty]
    exact mul_nonneg (zero_le_one.trans hC) (exp_pos _).le
  let P := fun (i : Test) (ξ : Timeline) => value s i ξ ≤ K*u*m
  have hc (i : Test) (hi : i ∈ tests T r m B) :
      Except process (K*exp (-u)/r^4) (P i) := by
    have he := (hR r h).1 m hm _ _ _ (tests_near hi hr) u hu
    have hh : Except (grid 1 i.1.2) (K*exp (-u)/r^4)
        (fun ω => cost {i.2.1} {i.2.2} ω ≤ K*u*m) := by
      simp only [Comparison.Endpoint.Except,not_le]
      exact (le_div_iff₀' (by positivity)).mpr he
    exact hh.pull (blocks_law (by positivity) _)
  have hf : Except process ((tests T r m B).card*(K*exp (-u)/r^4))
      (fun ξ => maximum T r m s B ξ ≤ C*u*m) := by
    apply (Drift.all_except hc).imp
    intro ξ hξ
    refine (add_le_add_left ((Finset.sup'_le_iff _ _).mpr hξ) _).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hCK (zero_le_one.trans hu'),
      mul_le_mul_of_nonneg_left hu' speed_pos.le]
  simp only [Comparison.Endpoint.Except,not_le] at hf
  refine hf.trans ((mul_le_mul_of_nonneg_right (tests_card hT hr hB m)
    (by positivity : 0 ≤ K*exp (-u)/r^4)).trans ?_)
  have hw : count T D*K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hw (exp_pos _).le)
  exact le_of_eq (by field_simp)

theorem simultaneous (D : ℝ) (hA : 1 ≤ A) (hT : 0 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r m s : ℝ), Scale A r m → 0 ≤ s →
      ∀ B : Box, (B.card:ℝ) ≤ D*r → ∀ u : ℝ, 1 ≤ u →
      process.real {ξ | ¬AllBound T r m s B (clocksAt ξ) (C*u*m)} ≤ C*exp (-u) := by
  obtain ⟨C,hC,h⟩ := maximum_tail D hA hT
  refine ⟨C,hC,?_⟩
  intro r m s hm hs B hB u hu
  refine le_trans ?_ (h r m s hm hs B hB u hu)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [maximal_cost T r m s B] with ξ hξ he
  exact lt_of_not_ge fun h => he fun a b x y hp => (hξ a b x y hp).trans h

theorem exponential (D : ℝ) (hA : 1 ≤ A) (hT : 0 ≤ T) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (r m s : ℝ), Scale A r m → 0 ≤ s →
      ∀ B : Box, (B.card:ℝ) ≤ D*r →
      Integrable (fun ξ => exp (c/m*maximum T r m s B ξ)) process ∧
      (∫ ξ, exp (c/m*maximum T r m s B ξ) ∂process) ≤ C := by
  obtain ⟨K,hK,h⟩ := maximum_tail D hA hT
  have hK' := zero_lt_one.trans_le hK
  obtain ⟨C,hC,hc⟩ := EndpointMoments.exponential_of_tail zero_lt_one hK'
  let c := 1/(4*K)
  have h₁ : 0 < c := by unfold c;positivity
  refine ⟨c,C,h₁,hC,?_⟩
  intro r m s hm hs B hB
  have hd := measurable_maximum T r m hs B
  have hp := div_pos h₁ hm.pos
  have hi : Integrable (fun ξ => exp (c/m*maximum T r m s B ξ)) process := by
    apply (integrable_const (exp (c/m*(speed*(2*r+16))))).mono'
      (measurable_const.mul hd).exp.aestronglyMeasurable
    filter_upwards with ξ
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_monotone (mul_le_mul_of_nonneg_left (maximum_cap hm.base _ _ _ _ ξ) hp.le)
  refine ⟨hi,hc (K*m) (c/m) (mul_pos hK' hm.pos) hp ?_ _ hd hi ?_⟩
  · have hm' := hm.pos
    unfold c
    exact le_of_eq (by field_simp)
  intro u hu
  rw [← mul_assoc,mul_comm u,neg_one_mul]
  exact h _ _ _ hm hs B hB u hu

theorem width_large (L : ℝ) :
    ∀ᶠ r : ℝ in atTop, ∀ A m : ℝ, Scale A r m → L ≤ widthAt r m := by
  filter_upwards [eventually_ge_atTop L,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 45/100)).eventually_ge_atTop (speed*L)]
    with r hr hp A m h
  rcases le_or_gt L 0 with h₀|h₀
  · exact h₀.trans h.width_pos.le
  have h₁ := zero_lt_one.trans_le h.base
  have h₂ := div_pos h₀ h₁
  have h₃ := (div_le_one h₁).mpr hr
  apply (div_le_iff₀' h₁).mp
  apply le_width ⟨h₂.le,h₃⟩
  apply (Fields.loss_linear (by rw [abs_of_pos h₂];exact h₃)).trans
  rw [abs_of_pos h₂,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hp.trans h.lower) h₁.le

theorem point (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r m s : ℝ), Scale A r m → 0 ≤ s →
      ∀ x y : ℤ, |(y:ℝ)-x| ≤ widthAt r m / 16 + 8 → ∀ u : ℝ, 1 ≤ u →
      process.real {ξ | C*u*m < BoxBounds.Z (clocksAt ξ) s (s+r) x y} ≤ C*exp (-u) := by
  obtain ⟨K,hK,h⟩ := simultaneous 2 hA (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (width_large 128)
  let C := max K (speed*R)
  have hCK : K ≤ C := le_max_left _ _
  have hC := hK.trans hCK
  refine ⟨C,hC,?_⟩
  intro r m s hm hs x y hxy u hu
  have h₀ := hm.one
  have h₁ := hm.base
  have hp := zero_lt_one.trans_le hC
  rcases le_total r R with hr|hr
  · have hv : speed*r ≤ C*u*m := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hr speed_pos.le).trans ((le_max_right _ _).trans
        (le_mul_of_one_le_right hp.le (one_le_mul_of_one_le_of_one_le hu h₀)))
    have he : {ξ | C*u*m < BoxBounds.Z (clocksAt ξ) s (s+r) x y} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro ξ hh
      have hl := Z_le (clocksAt ξ) (by linarith : s ≤ s+r) x y
      rw [add_sub_cancel_left] at hl
      exact (not_le.mpr hh) (hl.trans hv)
    rw [he,measureReal_empty]
    positivity
  have hpair : Pair 1 r m s {x,y} s (s+r) x y := by
    refine ⟨by simp,by simp,le_rfl,by linarith,by linarith,by linarith,Or.inr ⟨by linarith,?_⟩⟩
    linarith only [hxy,hR r hr A m hm]
  have hB : (({x,y} : Box).card:ℝ) ≤ 2*r := by
    have he : ({x,y} : Box).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    exact (Nat.cast_le.mpr he).trans (by push_cast;linarith)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((h _ _ _ hm hs _ hB u hu).trans
    (mul_le_mul_of_nonneg_right hCK (exp_pos _).le))
  intro ξ hh hb
  exact (not_le.mpr hh) ((hb s (s+r) x y hpair).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK (by linarith)) (by linarith)))

end

end KPZ.BoxBounds
