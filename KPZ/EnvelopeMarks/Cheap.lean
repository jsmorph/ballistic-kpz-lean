module

public import KPZ.EnvelopeMarks.Transfer

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

open Fields.Contact

variable {α C D L' : ℝ} {ω : Slice}

def radius (α : ℝ) (t : ℝ≥0) : ℝ := ⌈realSpan α t⌉₊

theorem radius_nonneg (α : ℝ) (t : ℝ≥0) : 0 ≤ radius α t := Nat.cast_nonneg _

theorem Rates.radius_le (h : Rates α ξ) (ht : 1 ≤ t) : radius α t ≤ 2*t := by
  have ha := h.allowed ht
  have he : realSpan α t ≤ t := ha.width_le
  have hl : 0 < realSpan α t := ha.width_pos
  exact (Nat.ceil_lt_add_one hl.le).le.trans (by linarith [show 1 ≤ (t:ℝ) by exact_mod_cast ht])

theorem Rates.start (h : Rates α ξ) (ht : 1 ≤ t) (hw : 1 ≤ spatialWidth t) :
    radius α t ≤ 2*ratio α t*spatialWidth t := by
  have ha := h.allowed ht
  have hr := h.ratio_one ht
  have hh : realScale α t/t ≤ ratio α t*(beta t/t) := by
    rw [←mul_div_assoc,ratio_eq]
    exact div_le_div_of_nonneg_right (by linarith [ha.pos]) ha.time.le
  have hv := compare_width (div_pos ha.pos ha.time) (div_pos (beta_pos t) ha.time) hr hh
  have h₀ : realSpan α t ≤ ratio α t*spatialWidth t := by
    rw [realSpan,spatialWidth,angularWidth,mul_left_comm (ratio α t)]
    exact mul_le_mul_of_nonneg_left hv ha.time.le
  refine (Nat.ceil_lt_add_one (show 0 < realSpan α t from ha.width_pos).le).le.trans ?_
  linarith only [h₀,one_le_mul_of_one_le_of_one_le hr hw]

def Cheap (α : ℝ) (t : ℝ≥0) (C u : ℝ) (ω : Slice) : Prop :=
  ∀ x y : ℤ, |(x:ℝ)| ≤ radius α t → |(y:ℝ)-x| ≤ t →
    B t (y-x)/C - C*u*realScale α t ≤ Q0 t x y ω

theorem Cheap.mono (hc : Cheap α t C u ω) (hC : 1 ≤ C) (hD : C ≤ D) (hu : 1 ≤ u) :
    Cheap α t D u ω := by
  intro x y hx hy
  apply le_trans _ (hc x y hx hy)
  exact sub_le_sub (div_le_div_of_nonneg_left (B_nonneg _ _) (zero_lt_one.trans_le hC) hD)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (zero_le_one.trans hu))
      (realScale_pos _ _).le)

theorem Cheap.absolute (hc : Cheap α t C u ω) (hC : 1 ≤ C) (hu : 1 ≤ u)
    (hx : |(x:ℝ)| ≤ radius α t) (hy : |(y:ℝ)-x| ≤ t) :
    |Q0 t x y ω-B t (y-x)| ≤ speed*t+C*u*realScale α t := by
  have ha := realScale_pos α t
  have hq : Q0 t x y ω ≤ speed*t := sub_le_self _ (score0_nonneg _ _ _)
  have hb := B_nonneg t (y-x)
  exact abs_le.mpr ⟨by linarith only [hc x y hx hy,B_upper t (y-x),div_nonneg hb (zero_le_one.trans hC)],
    by linarith only [hq,hb,show 0 ≤ C*u*realScale α t by positivity]⟩

theorem Rates.cheap_large (h : Rates α ξ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u →
      (clocks t).real {ω | ¬Cheap α t C u ω} ≤ 14*exp (-u) := by
  obtain ⟨R⟩ := regime_exists
  obtain ⟨C,hC,hg⟩ := R.lower
  have hC' := zero_lt_one.trans_le hC
  refine ⟨6*C,by linarith,?_⟩
  filter_upwards [hg,eventually_ge_atTop 1,(spatialWidth_tendsto beta_growth).eventually_ge_atTop 1]
    with t hg ht hw u hu
  let D := 2 * ratio α t
  have hd : 1 ≤ D := by unfold D;linarith [h.ratio_one ht]
  have hp := zero_lt_one.trans_le hd
  have ha := h.allowed ht
  have h₁ := hg D (u+D) hd (by linarith)
  have h₂ : D * exp (-D) ≤ 1 := by
    rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith [add_one_le_exp D]
  have h₃ : 14*D*exp (-(u+D)) ≤ 14*exp (-u) := by
    rw [neg_add,exp_add,show 14*D*(exp (-u)*exp (-D)) = 14*exp (-u)*(D*exp (-D)) by ring]
    exact mul_le_of_le_one_right (by positivity) h₂
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h₁.trans h₃)
  intro ω ho hg
  apply ho
  intro x y hx hy
  have ha' := ha.pos
  have hd' : D*beta t = 4*realScale α t := by
    unfold D
    rw [mul_assoc,ratio_eq];ring
  have hb : C*(u+D)*beta t ≤ 6*C*u*realScale α t := by
    linarith only [mul_le_mul_of_nonneg_left ha.lower (show 0 ≤ C*u by positivity),
      congrArg (fun z => C*z) hd',
      mul_le_mul_of_nonneg_left hu (show 0 ≤ C*realScale α t by positivity)]
  have hl : B t (y-x)/(6*C) ≤ B t (y-x)/C :=
    div_le_div_of_nonneg_left (B_nonneg _ _) hC' (by linarith)
  apply le_trans (sub_le_sub hl hb)
  by_cases he : passageScore x y ω = ⊥
  · have hq : Q0 t x y ω = speed*t := by simp [Q0,score0,he]
    rw [hq]
    have htβ := beta_pos t
    exact (sub_le_self _ (by positivity : 0 ≤ C*(u+D)*beta t)).trans
      ((div_le_self (B_nonneg _ _) hC).trans (B_upper _ _))
  rw [sub_le_iff_le_add,div_le_iff₀' hC']
  exact (reference_lower _ _).trans (hg _ _ (hx.trans (h.start ht hw)) he)

theorem Rates.sites (h : Rates α ξ) (ht : 1 ≤ t) {T : ℝ} (hT : (t:ℝ) ≤ T)
    (hx : |(x:ℝ)| ≤ radius α t) (hy : |(y:ℝ)-x| ≤ t) :
    (x,y) ∈ (band 0 (3*T)) ×ˢ (band 0 (3*T)) := by
  simp only [Finset.mem_product,mem_band,sub_zero]
  have hx' := hx.trans (h.radius_le ht)
  exact ⟨by linarith [t.coe_nonneg],
    by linarith only [abs_sub_abs_le_abs_sub (y:ℝ) x,hx',hy,hT]⟩

theorem Rates.cheap (h : Rates α ξ) :
    ∃ C H : ℝ, 1 ≤ C ∧ 1 ≤ H ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ u : ℝ, 1 ≤ u →
      (clocks t).real {ω | ¬Cheap α t C u ω} ≤ H*exp (-u) := by
  obtain ⟨C,hC,hc⟩ := h.cheap_large
  obtain ⟨T,hT⟩ := eventually_atTop.mp hc
  let F := band 0 (3*T) ×ˢ band 0 (3*T)
  let K := max C (4+speed*T)
  let H := max 14 (F.card:ℝ)
  have hK : 1 ≤ K := hC.trans (le_max_left _ _)
  have hH : 14 ≤ H := le_max_left _ _
  refine ⟨K,H,hK,by linarith,?_⟩
  intro t ht u hu
  rcases le_total T t with he|he
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      ((hT t he u hu).trans (mul_le_mul_of_nonneg_right hH (exp_pos _).le))
    exact fun _ hw he => hw (Cheap.mono he hC (le_max_left _ _) hu)
  let E (p : ℤ × ℤ) := {ω | Q0 t p.1 p.2 ω < -((1+u)*beta t)}
  have hp (p : ℤ × ℤ) : (clocks t).real (E p) ≤ exp (-u) := by
    have hh := seed_lower (zero_lt_one.trans_le ht) (p.2-p.1) u
    have hm : MeasurableSet {ω | Q0 t 0 (p.2-p.1) ω < -((1+u)*beta t)} :=
      measurableSet_lt (measurable_Q0 _ _ _) measurable_const
    rw [←(relabel_clocks (Equiv.addRight p.1) t).measureReal_preimage hm.nullMeasurableSet] at hh
    apply le_trans _ hh
    exact measureReal_mono (fun ω hω => by
      simpa only [E,Set.mem_preimage,Set.mem_ofPred_eq,Q0_shift,sub_add_cancel,zero_add] using hω)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le F E).trans
      ((Finset.sum_le_sum (fun p _ => hp p)).trans ?_))
  · intro ω hw
    by_contra hh
    apply hw
    intro x y hx hy
    have he' := NNReal.coe_le_coe.mpr he
    have hv : -((1+u)*beta t) ≤ Q0 t x y ω :=
      le_of_not_gt (fun hz => hh (Set.mem_iUnion₂.mpr ⟨(x,y),h.sites ht he' hx hy,hz⟩))
    have hm := ((div_le_self (B_nonneg t (y-x)) hK).trans (B_upper t _)).trans
      (mul_le_mul_of_nonneg_left he' speed_pos.le)
    have hg := h.allowed ht
    have hb := mul_le_mul_of_nonneg_left hg.lower (by positivity : 0 ≤ 1+u)
    have hd := mul_le_mul_of_nonneg_left (show 4+speed*T ≤ K from le_max_right _ _)
      (by have := hg.pos; positivity : 0 ≤ u*realScale α t)
    linarith only [hv,hm,hb,hd,le_mul_of_one_le_left hg.pos.le hu,
      le_mul_of_one_le_right (mul_nonneg speed_pos.le T.coe_nonneg)
        (one_le_mul_of_one_le_of_one_le hu hg.one)]
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

end
end KPZ.EnvelopeMarks
