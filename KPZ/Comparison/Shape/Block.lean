module

public import KPZ.Comparison.Shape.Uniform

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}

def Block (q ε : ℝ) (t : ℝ≥0) (C p r : ℝ) (k : ℤ) (ω : Slice) :=
  (∀ i ∈ cell (cellSize t) k, Raw false i (maxSpeed*t+C*r) ω) ∧
    Panel q ε t (C*r) (C*r^p*beta t) k ω

theorem Block.move (h : Block q ε t C p r 0 (fromSiteAt (k*cellSize t) ω)) :
    Block q ε t C p r k ω := by
  let z := k*(cellSize t:ℤ)
  have h₀ (i : ℤ) (hi : i ∈ cell (cellSize t) k) : i-z ∈ cell (cellSize t) 0 := by
    simp only [cell,Finset.mem_Ico,zero_mul,zero_add] at *
    unfold z
    omega
  constructor
  · intro i hi j l hl
    have hx := h.1 (i-z) (h₀ _ hi) (j-z) l
    simpa only [z,scoreAt_shift,sub_add_cancel,Int.cast_sub,sub_sub_sub_cancel_right] using
      hx (by simp only [z,scoreAt_shift,sub_add_cancel,hl])
  intro i hi j
  have hx := h.2 (i-z) (h₀ _ hi) (j-z)
  constructor
  · simpa only [fromSiteAt,Q0,score0,score_shift,sub_add_cancel,z,Int.cast_sub,sub_sub_sub_cancel_right] using hx.lower
  · simpa only [fromSiteAt,Q0,score0,score_shift,sub_add_cancel,z,Int.cast_sub,sub_sub_sub_cancel_right] using hx.upper
  · simpa only [fromSiteAt,score_shift,sub_add_cancel,z,Int.cast_sub,sub_sub_sub_cancel_right] using hx.truePath

theorem block (h : Endpoint.Hypotheses) (hq : Cone q) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ r : ℝ, 1 ≤ r → ∀ k : ℤ,
      Except (clocks t) (C*exp (-r)) (Block q ε t C p r k) := by
  obtain ⟨C,p,hC,hp,he⟩ := panel h hq hε hε'
  let H := C + 9*exp 1
  have hH : C ≤ H := le_add_of_nonneg_right (by positivity)
  refine ⟨H,p,hC.trans hH,hp,?_⟩
  intro t ht r hr k
  have hr₀ := zero_lt_one.trans_le hr
  have h₀ : Except (clocks t) (H * exp (-r)) (Block q ε t H p r 0) := by
    unfold H
    rw [add_mul]
    apply ((he t ht r hr).and (raw_union ht r)).imp
    rintro ω ⟨h₁,h₂⟩
    constructor
    · exact fun _ hi _ _ hl => (h₂ _ hi _ _ hl).trans
        (add_le_add le_rfl (le_mul_of_one_le_left hr₀.le (hC.trans hH)))
    exact fun _ hi j => (h₁ _ hi j).mono (mul_le_mul_of_nonneg_right hH hr₀.le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH (by positivity)) (beta_pos _).le)
  exact (h₀.pull (fromSiteAt_law (k*cellSize t) t)).imp (fun _ hh => hh.move)

end
end KPZ.Comparison.Shape
