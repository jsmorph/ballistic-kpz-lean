module

public import KPZ.SlabGraph.Edge

@[expose] public section

namespace KPZ.SlabGraph

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields BoxBounds Comparison.Endpoint
noncomputable section

variable {n s : ℕ} {a b A u v C D K q δ ε : ℝ} {x y : ℤ}

open Barrier
variable {m : ℕ} {ω : Slice}

open PressureBlocks

theorem edge_or_long :
    ∀ᶠ s : ℕ in atTop, ∀ m : ℕ, 20*s ≤ m → ∀ a : ℝ, ∀ x y : ℤ, ∀ u : ℝ,
      Except (clocks s) (exp (-u)/(s:ℝ)^2) fun ω =>
        edge s m a x y ω = Q0 s x y ω / a ∨ (s:ℝ) ≤ 2*u := by
  filter_upwards [polynomial_decay (a:=1) (d:=1/2) zero_lt_one (by norm_num) 1 0 2,
    eventually_gt_atTop 0] with s hd hs m hm a x y u
  by_cases h : (s:ℝ) ≤ 2*u
  · exact (Except.of_ae (ae_of_all _ fun _ => Or.inr h)).mono (by positivity)
  simp only [one_mul,pow_zero,rpow_one] at hd
  have he : exp (-(s:ℝ)) ≤ exp (-u)/(s:ℝ)^2 := by
    rw [show -(s:ℝ) = -((s:ℝ)/2)+-(1/2)*s by ring,exp_add]
    exact le_trans (mul_le_mul (exp_le_exp.mpr (by linarith : -((s:ℝ)/2) ≤ -u))
      hd (exp_pos _).le (exp_pos _).le) (by rw [← div_eq_mul_one_div])
  exact ((edge_failure hm x y a).mono he).imp fun _ hω => Or.inl hω

private theorem low :
    ∀ᶠ s : ℕ in atTop, ∀ A a : ℝ, Scale A s a → ∀ x y : ℤ, ∀ u : ℝ, 1 ≤ u →
      Except (clocks s) (exp (-u)/(s:ℝ)^2) fun ω => -(u*a) ≤ Q0 s x y ω := by
  filter_upwards [saves 2,eventually_gt_atTop 0] with s hh hs A a ha x y u hu
  have hp : MeasurePreserving (slab 0 s) (grid 1 s) (clocks s) := by
    simpa using slab_law (Nat.zero_le s) le_rfl
  change (clocks s).real {ω | -(u*a) ≤ Q0 s x y ω}ᶜ ≤ _
  rw [← hp.measureReal_preimage
    (measurableSet_le (measurable_const (a := -(u*a))) (measurable_Q0 s x y)).compl.nullMeasurableSet]
  apply le_trans _ ((le_div_iff₀' (by positivity : (0:ℝ)<(s:ℝ)^2)).mpr
    (hh {x} {y} (Or.inl ⟨x,rfl⟩) u hu))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  have h₀ : Q0 s x y (slab 0 s ω) < -(u*a) := lt_of_not_ge hω
  rw [Q0,NNReal.coe_natCast] at h₀
  have hv := speed_pos
  have ha' := ha.pos
  rcases eq_or_ne (passageScore x y (slab 0 s ω)) ⊥ with he|he
  · simp [score0,he] at h₀
    exfalso
    linarith [mul_pos (zero_lt_one.trans_le hu) ha',mul_nonneg hv.le (Nat.cast_nonneg s)]
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp he
  rw [score0_eq hk.symm] at h₀
  obtain ⟨D,w,hw,hy,hscore⟩ := score_has_path hk.symm
  refine ⟨(0,x),⟨by simp,rfl⟩,(s,y),⟨by simp,rfl⟩,by simp,D,k,⟨w,hw,hy,hscore.ge⟩,?_⟩
  simpa only [Nat.sub_zero,NNReal.coe_natCast] using
    h₀.trans_le (neg_le_neg (mul_le_mul_of_nonneg_left ha.lower (zero_le_one.trans hu)))

private theorem high (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ a : ℝ, Scale A s a → ∀ x y : ℤ,
      ∀ u : ℝ, 1 ≤ u → Except (clocks s) (C*exp (-u)/(s:ℝ)^2) fun ω =>
        |(y:ℝ)-x| ≤ widthAt s a / 8 → Q0 s x y ω ≤ C*u*a := by
  obtain ⟨C,hC,hh⟩ := single hA 2
  refine ⟨C,hC,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hh,
    eventually_gt_atTop 0] with s hh hs a ha x y u hu
  by_cases h : |(y:ℝ)-x| ≤ widthAt s a / 8
  case neg =>
    exact (Except.of_ae (ae_of_all _ fun _ h' => (h h').elim)).mono (by positivity)
  have hp : MeasurePreserving (slab 0 s) (grid 1 s) (clocks s) := by
    simpa using slab_law (Nat.zero_le s) le_rfl
  have he := hh a ha s x y
    ⟨by linarith,Or.inr ⟨by linarith,h⟩⟩ u hu
  simp only [Comparison.Endpoint.Except,h,true_implies]
  change (clocks s).real {ω | Q0 s x y ω ≤ C*u*a}ᶜ ≤ _
  rw [← hp.measureReal_preimage
    (measurableSet_le (measurable_Q0 s x y) (measurable_const (a := C*u*a))).compl.nullMeasurableSet]
  apply le_trans _ ((le_div_iff₀' (by positivity)).mpr he)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hp.quasiMeasurePreserving.ae (finite_depth s)] with ω hw
  exact fun hω => lt_of_not_ge (fun hh => hω ((score_le_cost (hw x)).trans hh))

theorem edge_extreme (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ m, 20*s ≤ m → ∀ a, Scale A s a →
      ∀ x y : ℤ, ∀ u : ℝ, 1 ≤ u →
      Except (clocks s) (C*exp (-u)/(s:ℝ)^2) fun ω =>
        -(C*u) ≤ edge s m a x y ω ∧
          (|(y:ℝ)-x| ≤ widthAt s a / 8 → edge s m a x y ω ≤ C*u) := by
  obtain ⟨C,hC,hh⟩ := high hA
  refine ⟨C+20,by linarith,?_⟩
  filter_upwards [hh,low,edge_or_long] with s hh hl he m hm a ha x y u hu
  have h := (hl A a ha x y u hu).and ((hh a ha x y u hu).and (he _ hm a x y u))
  apply ((h.and (Except.of_ae ((finite_depth s).mono fun _ h => h x))).mono
    (d := (C+20)*exp (-u)/(s:ℝ)^2) ?_).imp
  · rintro ξ ⟨⟨h₁,h₂,h₃⟩,h₄⟩
    have ha' := ha.pos
    have hr := zero_lt_one.trans_le hu
    constructor
    · have hs : -(u*a) ≤ speed*s-scoreIn m x y ξ := by
        rw [Q0,NNReal.coe_natCast] at h₁
        exact h₁.trans (sub_le_sub_left (scoreIn_le m y h₄) _)
      rw [edge,le_div_iff₀ ha']
      linarith only [hs,le_mul_of_one_le_left (mul_pos hr ha').le
        (by linarith : 1 ≤ C+20)]
    intro hx
    rcases h₃ with h₃|h₃
    · rw [h₃,div_le_iff₀ ha']
      linarith only [h₂ hx,mul_pos hr ha']
    rw [edge,div_le_iff₀ ha']
    have hs := mul_le_mul speed_ten h₃ (Nat.cast_nonneg _) (by norm_num)
    linarith only [hs,Nat.cast_nonneg (α := ℝ) (scoreIn m x y ξ),
      le_mul_of_one_le_right hr.le ha.one,mul_nonneg (zero_le_one.trans hC) (mul_pos hr ha').le]
  rw [add_zero,← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by linarith [exp_pos (-u)]) (by positivity)

end

end KPZ.SlabGraph
