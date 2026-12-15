module

public import KPZ.AiryOne.Pairing
public import KPZ.AiryOne.Reflection.Theorem

@[expose] public section

namespace KPZ.AiryOne

open KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint MeasureTheory
open Filter Topology Real Reflection
noncomputable section

variable {c x y u v z M C B a d : ℝ}

private def hit (n : ℕ) (left : Bool) (x z u : ℝ) : ℝ :=
  hittingAiryKernel (flat n) left ⟨1,zero_lt_one⟩ x z u

private theorem hit_decay (x b : ℝ) (hM : 0 < M) (h : 1 ≤ x+M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (left : Bool) (z u : ℝ), b ≤ u →
      |hit n left x z u| ≤ C * exp (-M*(|z|+u)) := by
  obtain ⟨C,hC,hc⟩ := Reflection.hit_bound x b hM
  obtain ⟨B,hB,hb⟩ := free_bound h
  refine ⟨max C B,hC.trans_le (le_max_left _ _),?_⟩
  intro n left z u hu
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz]
    exact (hc n left z u hz hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  rw [hit,hit_nonpos n left x u hz,abs_of_nonpos hz,show -z+u = u-z by ring]
  exact (hb z u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

private theorem factors (x b : ℝ) (hM : 0 < M) (h : 1 ≤ x+M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (left : Bool) (z u : ℝ), b ≤ u →
      |free x z u| ≤ C * exp (-M*u+M*|z|) ∧
      |hit n left x z u| ≤ C * exp (-M*u-(M+1)*|z|) ∧
      |hit n left x z u| ≤ C * exp (-M*u+M*|z|) := by
  obtain ⟨C,hC,hc⟩ := hit_decay x b (M := M+1) (by positivity) (by linarith)
  obtain ⟨B,hB,hb⟩ := free_bound h
  let D := max B (C * exp (-b))
  have hD : 0 < D := hB.trans_le (le_max_left _ _)
  refine ⟨D,hD,?_⟩
  intro n left z u hu
  have ht : |hit n left x z u| ≤ D * exp (-M*u-(M+1)*|z|) := by
    refine (hc n left z u hu).trans <| le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right B (C * exp (-b))) (exp_pos _).le)
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hC.le
  refine ⟨(hb z u).trans ?_,ht,ht.trans ?_⟩
  · exact mul_le_mul (le_max_left _ _) (exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left (le_abs_self z) hM.le])) (exp_pos _).le hD.le
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    nlinarith [abs_nonneg z])) hD.le

private theorem pair_bound (hc : 0 < C)
    (ha : |a| ≤ C * exp (-M*u-(M+1)*|z|)) (hd : |d| ≤ B * exp (-M*v+M*|z|)) :
    |a*d| ≤ C*B * exp (-M*(u+v)) * exp (-|z|) := by
  rw [abs_mul]
  refine (mul_le_mul ha hd (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,mul_assoc (C*B),← exp_add,← exp_add]
  congr 2
  ring

private theorem hit_tendsto (left : Bool) (x z u : ℝ) :
    Tendsto (fun n => hit n left x z u) atTop (𝓝 (free x (-|z|) u)) := by
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz]
    exact hit_limit left x u hz
  rw [abs_of_nonpos hz,neg_neg]
  simp only [hit,hit_nonpos _ _ _ _ hz,free]
  exact tendsto_const_nhds

def integrand (n : ℕ) (x y u v z : ℝ) : ℝ :=
  mqrHeightIntegrand (flat n) ⟨1,zero_lt_one⟩ ![x,y] (0,u) (1,v) z

private theorem integrand_eq (n : ℕ) (x y u v z : ℝ) :
    integrand n x y u v z =
      hit n true (-x) z u * free y z v + free (-x) z u * hit n false y z v -
        hit n true (-x) z u * hit n false y z v := rfl

theorem measurable_integrand (n : ℕ) (x y u v : ℝ) : Measurable (integrand n x y u v) := by
  have hl := measurable_mqrHittingAiryKernel (flat n) true ⟨1,zero_lt_one⟩ (-x) u
  have hr := measurable_mqrHittingAiryKernel (flat n) false ⟨1,zero_lt_one⟩ y v
  exact ((hl.mul (measurable_free y v)).add ((measurable_free (-x) u).mul hr)).sub (hl.mul hr)

theorem integrand_limit (x y u v z : ℝ) :
    Tendsto (fun n => integrand n x y u v z) atTop (𝓝 (reflectedPart x y u v z)) := by
  have hl := hit_tendsto true (-x) z u
  have hr := hit_tendsto false y z v
  exact ((hl.mul_const (free y z v)).add (hr.const_mul (free (-x) z u))).sub (hl.mul hr)

theorem integrand_bound (x y b : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z u v : ℝ), b ≤ u → b ≤ v →
      |integrand n x y u v z| ≤ C * exp (-M*(u+v)) * exp (-|z|) := by
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (1+x),eventually_ge_atTop (1-y)]
    with M hM hx hy
  obtain ⟨C,hC,hl⟩ := factors (-x) b hM (by linarith)
  obtain ⟨B,hB,hr⟩ := factors y b hM (by linarith)
  refine ⟨3*C*B,by positivity,?_⟩
  intro n z u v hu hv
  obtain ⟨hu₁,hu₂,_⟩ := hl n true z u hu
  obtain ⟨hv₁,hv₂,hv₃⟩ := hr n false z v hv
  have h₁ := pair_bound hC hu₂ hv₁
  have h₂ := pair_bound hB hv₂ hu₁
  have h₃ := pair_bound hC hu₂ hv₃
  rw [mul_comm (hit n false y z v),add_comm v u] at h₂
  rw [integrand_eq]
  refine (abs_sub _ _).trans <| (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  linarith

end
end KPZ.AiryOne
