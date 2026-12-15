module

public import KPZ.EnvelopeBoxes.Chance
public import KPZ.EnvelopeBoxes.Join

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

open Comparison.Endpoint

private theorem estimate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} {P : Ω → Prop} {δ C : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hP : Except μ δ P)
    (hC : 0 ≤ C) (h : ∀ ω, f ω ≤ g ω + C) (he : ∀ᵐ ω ∂μ, P ω → f ω ≤ g ω) :
    (∫ ω, f ω ∂μ) ≤ (∫ ω, g ω ∂μ) + δ*C := by
  let S := toMeasurable μ {ω | ¬P ω}
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  have hp : μ.real S ≤ δ := by rw [measureReal_def,measure_toMeasurable]; exact hP
  have hi := (integrable_const (μ := μ) C).indicator hs
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp hC))
  rw [← smul_eq_mul,← integral_indicator_const C hs,← integral_add hg hi]
  apply integral_mono_ae hf (hg.add hi)
  filter_upwards [he] with ω he
  rw [Pi.add_apply]
  by_cases hb : ω ∈ S
  · rw [indicator_of_mem hb]
    exact h ω
  rw [indicator_of_notMem hb,add_zero]
  exact he (by_contra fun hn => hb (subset_toMeasurable μ _ hn))

variable {n l : ℕ} {z : ℤ} {b : ℝ}

def mgf (n : ℕ) (x y : ℤ) (b : ℝ) :=
  ∫ ω, exp (b*cost {x} {y} ω) ∂grid 1 n

theorem mgf_nonneg (n : ℕ) (x y : ℤ) (b : ℝ) : 0 ≤ mgf n x y b :=
  integral_nonneg fun _ => (exp_pos _).le

theorem mgf_bound (hb : 0 ≤ b) (x y : ℤ) (ω : Sample n) :
    exp (b*cost {x} {y} ω) ≤ exp (b*(speed*n)) :=
  exp_monotone (mul_le_mul_of_nonneg_left (capped_upper _ _) hb)

theorem mgf_integrable (hb : 0 ≤ b) (n : ℕ) (x y : ℤ) :
    Integrable (fun ω => exp (b*cost {x} {y} ω)) (grid 1 n) := by
  apply (integrable_const (exp (b*(speed*n)))).mono'
    (measurable_const.mul (cost_measurable _ _)).exp.aestronglyMeasurable
  filter_upwards with ω
  rw [norm_of_nonneg (exp_pos _).le]
  exact mgf_bound hb _ _ _

theorem mgf_le (hb : 0 ≤ b) (n : ℕ) (x y : ℤ) :
    mgf n x y b ≤ exp (b*(speed*n)) :=
  (integral_mono (mgf_integrable hb n x y)
    (integrable_const _) (mgf_bound hb x y)).trans (by simp)

theorem mgf_split (hb : 0 ≤ b) (hb' : b*speed ≤ 1/192)
    (hn : 0 < n) (hl : 0 < l) (hm : l+n ≤ 3*l) (hk : l+n ≤ 3*n)
    (hx : |(y:ℝ)-x| ≤ 3/4*l) (hy : |(z:ℝ)-y| ≤ 3/4*n) :
    mgf (l+n) x z b ≤ mgf l x y b * mgf n y z b + 2 := by
  have hp := append_grid 1 l n
  have he := ((viable hl hx).pull (measurePreserving_fst (ν := grid 1 n))).and
    ((viable hn hy).pull (measurePreserving_snd (μ := grid 1 l)))
  have hv : (exp (-(l:ℝ)/64)+exp (-(n:ℝ)/64))*exp (b*(speed*(↑(l+n:ℕ)))) ≤ 2 := by
    rw [add_mul,← exp_add,← exp_add,Nat.cast_add]
    have hm' : (l:ℝ)+n ≤ 3*l := by exact_mod_cast hm
    have hk' : (l:ℝ)+n ≤ 3*n := by exact_mod_cast hk
    have h := mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ (l:ℝ)+n)
    exact le_trans (add_le_add (exp_le_one_iff.mpr (by linarith))
      (exp_le_one_iff.mpr (by linarith))) (by norm_num)
  unfold mgf
  rw [← integral_preserving hp (f := fun ω => exp (b*cost {x} {z} ω)) (measurable_const.mul (cost_measurable _ _)).exp,
    ← integral_prod_mul]
  refine (estimate (hp.integrable_comp_of_integrable (mgf_integrable hb (l+n) x z))
    ((mgf_integrable hb l x y).mul_prod (mgf_integrable hb n y z)) he
    (exp_pos _).le ?_ ?_).trans (add_le_add le_rfl hv)
  · exact fun p => (mgf_bound hb x z (Fin.append p.1 p.2)).trans
      (le_add_of_nonneg_left (mul_nonneg (exp_pos _).le (exp_pos _).le))
  filter_upwards [(measurePreserving_fst (ν := grid 1 n)).quasiMeasurePreserving.ae
    (coherent_ae 1 l),(measurePreserving_snd (μ := grid 1 l)).quasiMeasurePreserving.ae
      (coherent_ae 1 n)] with p hω hν he
  simp only [Function.comp_apply,← exp_add,← mul_add]
  exact exp_monotone (mul_le_mul_of_nonneg_left (append_cost hω hν he.1 he.2) hb)

private theorem exp_quarter {u : ℝ} (hu : u ≤ 1/4) : exp u ≤ 4/3 := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-u)) (exp_pos u).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  linarith only [h,mul_le_mul_of_nonneg_right hu (exp_pos u).le]

private theorem large_exp {u : ℝ} (v : ℝ) (hu : 10/9*u = v) :
    exp u ≤ 4/3 + 1/64 * exp v + exp 1000 := by
  rcases le_total u 1000 with h|h
  · exact (exp_monotone h).trans (le_add_of_nonneg_left (by positivity))
  have hl : 64 ≤ exp (v-u) := le_trans (by linarith) (add_one_le_exp _)
  have hh := mul_le_mul_of_nonneg_right hl (exp_pos u).le
  rw [← exp_add,sub_add_cancel] at hh
  linarith only [hh,exp_pos 1000]

private theorem shrink {K : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hk : b*K ≤ 1/4)
    (hp : (grid 1 n).real {ω | ¬Passage ω {x} {y} (K*a)} ≤ 1/(4*exp 1000))
    (hh : mgf n x y (b/(9/10*a)) ≤ 6) :
    mgf n x y (b/a) ≤ 2 := by
  let d := b/(9/10*a)
  have hd : 0 ≤ d := by unfold d; positivity
  have he : Except (grid 1 n) (1/(4*exp 1000)) (fun ω => Passage ω {x} {y} (K*a)) := hp
  have hi := mgf_integrable hd n x y
  have h := estimate (mgf_integrable (div_nonneg hb ha.le) n x y)
    ((integrable_const (4/3:ℝ)).add (hi.const_mul (1/64:ℝ))) he
    (exp_pos 1000).le (fun ω => large_exp _ (by unfold d;ring)) (by
      filter_upwards with ω hω
      apply le_trans _ (le_add_of_nonneg_right
        (show 0 ≤ (1/64:ℝ) * exp (d * cost {x} {y} ω) by positivity))
      apply exp_quarter
      exact (mul_le_mul_of_nonneg_left hω.bound (div_nonneg hb ha.le)).trans
        ((le_of_eq (by field_simp : b/a*(K*a)=b*K)).trans hk))
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,integral_const,
    probReal_univ,one_smul,show 1/(4*exp 1000)*exp 1000=1/4 by field_simp] at h
  unfold mgf at hh ⊢
  exact h.trans (by linarith only [hh])

theorem mgf_two :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ (n : ℕ) (x y : ℤ) (a : ℝ), Aimed n x y a →
      mgf n x y (b/a) ≤ 2 := by
  obtain ⟨K,hK,h⟩ := probable (by positivity : (0:ℝ) < 1/(4*exp 1000))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and halves)
  have hK₀ := zero_lt_one.trans_le hK
  have hv := speed_pos
  let b := min (1/(4*K)) (1/(192*speed*(N+1)))
  have hb : 0 < b := by unfold b; positivity
  have h₁ : b*(4*K) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have h₂ : b*(192*speed*(N+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₃ : b*speed ≤ 1/192 := by
    linarith only [h₂,show 0 ≤ b*speed*N by positivity]
  refine ⟨b,hb,by linarith only [h₁,le_mul_of_one_le_right hb.le hK],?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y a ha
    have hp := ha.pos
    rcases le_total n N with hn|hn
    · apply (mgf_le (by positivity) _ _ _).trans
      apply le_trans _ (by norm_num : (4:ℝ)/3 ≤ 2)
      apply exp_quarter
      apply (mul_le_mul (div_le_self hb.le ha.one)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hv.le) (by positivity) hb.le).trans
      linarith only [h₂,mul_pos hb hv]
    obtain ⟨hh,hs⟩ := hN n hn
    apply shrink hp hb.le (by linarith only [h₁]) (hh x y a ha)
    obtain ⟨i,j,hij,hi,hj,hi',hj',z,hi₁,hj₁⟩ := hs x y a ha
    subst n
    have h₄ := mgf_split (b := b/(9/10*a)) (by positivity) (by
      refine (mul_le_mul_of_nonneg_right (div_le_self hb.le ?_) hv.le).trans h₃
      exact hi₁.one) (by omega : 0 < j) (by omega : 0 < i) hi' hj'
      (hi₁.interior hi) (hj₁.interior hj)
    exact h₄.trans ((add_le_add_left (mul_le_mul (ih i (by omega) _ _ _ hi₁)
      (ih j (by omega) _ _ _ hj₁) (mgf_nonneg _ _ _ _) (by norm_num)) _).trans (by norm_num))

theorem point_tail :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (x y : ℤ) (a : ℝ), Aimed n x y a →
      ∀ u : ℝ, (grid 1 n).real {ω | K*u*a < cost {x} {y} ω} ≤ 2*exp (-u) := by
  obtain ⟨b,hb,hb',h⟩ := mgf_two
  refine ⟨1/b,(one_le_div hb).mpr hb',?_⟩
  intro n x y a ha u
  have hp := ha.pos
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀' (exp_pos _)]
  have he := (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun _ => (exp_pos _).le))
    (mgf_integrable (by positivity : 0 ≤ b/a) n x y) (exp u)).trans (h _ _ _ _ ha)
  refine le_trans (mul_le_mul_of_nonneg_left
    (measureReal_mono ?_ (measure_ne_top _ _)) (exp_pos _).le) he
  intro ω hω
  apply exp_monotone
  exact le_trans (le_of_eq (by field_simp : u=b/a*(1/b*u*a)))
    (mul_le_mul_of_nonneg_left (le_of_lt hω) (by positivity))

end
end KPZ.EnvelopeBoxes
