module

public import KPZ.Jump.Average.Change

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

namespace Average

open Fixed

variable {P Q₀ : FieldLaw} {ρ : ProbabilityMeasure ℝ} {μ μ' : Measure Duo}
    {S T₀ : Set ℝ} {θ : Params}

variable {w₀ : Sample}

def wave (x : ℝ) := Complex.exp ((x:ℂ) * Complex.I)

theorem wave_sub (x y : ℝ) : ‖wave x - wave y‖ ≤ |x-y| := by
  have he : wave x - wave y = (wave (x-y) - 1)*wave y := by
    rw [sub_mul,one_mul]
    simp only [wave,← Complex.exp_add,← add_mul,← Complex.ofReal_add,sub_add_cancel]
  have hn : ‖wave y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [he,norm_mul,hn,mul_one,wave,mul_comm]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y)

def mixed (θ : Params) (M : ℝ) (S : Set ℝ) (w : Sample) :=
  probe θ (Icc (-M) M) (Icc (-M) M) w - probe θ (Icc (-M) M) S w -
    probe θ S (Icc (-M) M) w + probe θ S S w

def sensitivity (θ : Params) := 4*(∑ j, |θ.α j|) *(∑ i, |θ.β i|)

theorem sensitivity_nonneg (θ : Params) : 0 ≤ sensitivity θ := by
  unfold sensitivity;positivity

theorem mixed_norm (θ : Params) (M : ℝ) (S : Set ℝ) (w : Sample) :
    ‖mixed θ M S w‖ ≤ 4 := by
  unfold mixed
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans
    ((add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans ?_))
  norm_num

theorem probe_mul (θ : Params) (S T : Set ℝ) (w : Sample) :
    probe θ S T w = wave (∑ j, θ.α j * Average.future θ T w j) *
      wave (∑ i, θ.β i * Average.past θ S w i) := by
  simp only [probe,vectorCharacter,wave,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem Stable.mixed_norm (h : Stable θ M d δ w₀) (hs : Cut M d x S) (hδ : 0 ≤ δ) :
    ‖mixed θ M S w₀‖ ≤ sensitivity θ * δ^2 := by
  let E := Icc (-M) M
  let a (T : Set ℝ) := ∑ j, θ.α j * Average.future θ T w₀ j
  let b (T : Set ℝ) := ∑ i, θ.β i * Average.past θ T w₀ i
  have he : mixed θ M S w₀ =
      (wave (a E)-wave (a S))*(wave (b E)-wave (b S)) := by
    simp only [mixed,probe_mul,a,b,E]
    ring
  have ha : |a E-a S| ≤ (∑ j, |θ.α j|) *(2*δ) := by
    unfold a
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (h.future hs hδ j).1 (abs_nonneg _)
  have hb : |b E-b S| ≤ (∑ i, |θ.β i|)*(2*δ) := by
    unfold b
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (h.past hs hδ i).1 (abs_nonneg _)
  rw [he,norm_mul]
  exact (mul_le_mul ((wave_sub _ _).trans ha) ((wave_sub _ _).trans hb)
    (norm_nonneg _) (by positivity)).trans_eq (by unfold sensitivity;ring)

def Avoid (θ : Params) (M δ x : ℝ) (w : Sample) :=
  ∀ i j, ¬ Twin M (10*δ) x θ.t θ.s (θ.x j) (θ.z i+w.1) (w.2.1.1,w.2.2)

theorem Stable.mixed_zero (h : Stable θ M d δ w₀) (hs : Cut M d x S) (hδ : 0 ≤ δ)
    (ha : Avoid θ M δ x w₀) : mixed θ M S w₀ = 0 := by
  by_cases he : Average.future θ (Icc (-M) M) w₀ = Average.future θ S w₀
  · simp [mixed,probe,he]
  obtain ⟨j,hj⟩ := not_forall.mp (mt funext he)
  have hi : Average.past θ (Icc (-M) M) w₀ = Average.past θ S w₀ :=
    funext fun i => by_contra fun hn => ha i j ⟨(h.future hs hδ j).2 hj,(h.past hs hδ i).2 hn⟩
  simp only [mixed,probe,hi]
  ring

end Average

end
end KPZ.Jump
