module

public import KPZ.Comparison.Shape.Panel

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}
  {c : ℝ} {S : ℝ≥0}

def outsideSet (q ε : ℝ) (t : ℝ≥0) (ω : Slice) :=
  ∀ i ∈ rangeBox (maxSpeed+2) t, ∀ j ∈ rangeBox (maxSpeed+2) t, Outer q ε t i j ω

theorem Cone.outside (hq : Cone q) (hw : WindowTail) (hε : 0 < ε) :
    ∃ c A : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < A ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ r : ℝ,
      Except (clocks t) (A * exp (-r)) (fun ω => r ≤ c*t → outsideSet q ε t ω) := by
  obtain ⟨c,hc,ho⟩ := hq.outer hw hε
  have hm : 0 < maxSpeed+2 := by linarith [maxSpeed_pos]
  let A := (2*(maxSpeed+2)+1)^2*(8/c^2)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨min (c/2) 1,A,by positivity,min_le_right _ _,hA,?_⟩
  intro t ht r
  by_cases hh : r ≤ min (c/2) 1*t
  · have hr := hh.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) t.coe_nonneg)
    exact (outer_union hc hm ho ht hr).imp fun _ hg _ => hg
  exact (Endpoint.Except.of_ae (ae_of_all _ fun _ e => (hh e).elim)).mono (by positivity)

theorem inner_range (h : Endpoint.Hypotheses) (hq : Cone q)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hc : 0 < c) :
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∃ S : ℝ≥0, ∀ t : ℝ≥0, 1 ≤ t → ∀ r : ℝ,
      1 ≤ r → Except (clocks t) (C * exp (-r))
        (fun ω => S ≤ t ∧ r ≤ (t:ℝ)^δ → r ≤ c*t ∧ CellRelative ε t q (C*r^p*beta t) 0 ω) := by
  obtain ⟨C,p,d,hC,hp,hd,hu⟩ := relative_of_growth h.angle h.centered h.growth hε hε' hq.lt
  let δ := min d (1/2)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨S,hs⟩ := eventually_atTop.mp
    (hu.and (rpow_sublinear (by unfold δ; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num) :
      δ < 1) hc))
  refine ⟨C,p,δ,hC,hp,hδ,S,?_⟩
  intro t ht r hr
  by_cases hh : S ≤ t ∧ r ≤ (t : ℝ)^δ
  · obtain ⟨hu,hi⟩ := hs t hh.1
    have he := hu _ hr (hh.2.trans (rpow_le_rpow_of_exponent_le
      (by exact_mod_cast ht) (min_le_left _ _)))
    rw [mul_right_comm C (beta t)] at he
    exact Endpoint.Except.imp (P := CellRelative ε t q (C*r^p*beta t) 0) he
      (fun _ h _ => ⟨hh.2.trans hi,h⟩)
  exact (Endpoint.Except.of_ae (ae_of_all _ fun _ e => (hh e).elim)).mono (by positivity)

theorem panel (h : Endpoint.Hypotheses) (hq : Cone q) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ r : ℝ, 1 ≤ r →
      Except (clocks t) (C*exp (-r)) (Panel q ε t (C*r) (C*r^p*beta t) 0) := by
  obtain ⟨c,A,hc,hc',hA,ho⟩ := hq.outside h.window hε
  obtain ⟨C,p,δ,hC,_,hδ,S,hi⟩ := inner_range h hq hε hε' hc
  let B := cap q*(maxSpeed*((S:ℝ)+1)+1)
  let H := 1+1/c+C+A+9*exp 1+B
  let P := max p (max 1 (1/δ))
  have hM := maxSpeed_pos
  have hB : 0 < B := by unfold B; exact mul_pos hq.cap_pos (by positivity)
  have hc₀ : 0 < 1/c := by positivity
  have hH : 1 ≤ H := by unfold H; linarith [exp_pos 1]
  have hH' : C ≤ H := by unfold H; linarith [exp_pos 1]
  have hP : 1 ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨H,P,hH,hP,?_⟩
  intro t ht r hr
  have he := ((hi t ht r hr).and (ho t ht r)).and (raw_union ht r)
  apply (he.mono (show C*exp (-r)+A*exp (-r)+9*exp 1*exp (-r) ≤ H*exp (-r)
    by rw [← add_mul,← add_mul]; apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
       unfold H; linarith)).imp
  rintro ω ⟨⟨hi,ho⟩,hw⟩
  have hr₀ := zero_lt_one.trans_le hr
  have ht₀ := zero_lt_one.trans_le ht
  have hb := beta_pos t
  by_cases hh : S ≤ t ∧ r ≤ (t:ℝ)^δ
  · obtain ⟨ha,hb'⟩ := hi hh
    have hu := ha.trans (mul_le_of_le_one_left t.coe_nonneg hc')
    have hl := near_panel (by positivity) ht₀ hb' hw hu (ho ha) (H*r)
    exact fun i h' j => (hl i h' j).mono le_rfl
      (mul_le_mul_of_nonneg_right (power_mono hr hC.le hH' (le_max_left _ _)) hb.le)
  apply rough_panel hq hε ht₀ hw hr₀.le
  · have h₁ : t ≤ ((S:ℝ)+1)*r^P := large_parameter hδ
      ((le_max_right _ _).trans (le_max_right _ _)) hr hh
    have h₂ := rpow_le_rpow_of_exponent_le hr hP
    rw [rpow_one] at h₂
    have h₃ : cap q*(maxSpeed*t+r) ≤ B*r^P := by
      unfold B
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hq.cap_pos.le
      linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hM.le]
    apply h₃.trans
    have h₄ : B ≤ H := by unfold H; linarith [exp_pos 1]
    exact (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (beta_one_le t))
  intro hl
  have h₁ : 1/c ≤ H := by unfold H; linarith [exp_pos 1]
  have h₂ := (mul_le_mul_of_nonneg_right h₁ hr₀.le).trans hl
  rw [one_div,inv_mul_le_iff₀ hc] at h₂
  exact ⟨h₂.trans (mul_le_of_le_one_left t.coe_nonneg hc'),ho h₂⟩

end
end KPZ.Comparison.Shape
