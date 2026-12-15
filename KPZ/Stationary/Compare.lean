module

public import KPZ.Stationary.Order

@[expose] public section

namespace KPZ.Stationary

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ ρ ν : LineLaw} {Q : FieldLaw} {τ : Time} {F : Passage} {f g : Line}
  {a b c d x y z v p q s t u ε δ C R : ℝ}

theorem precision (p q : ℝ) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧
      ε*(16+12*(p/2)^2) ≤ d^2 ∧ ε*(16+12*(q/2)^2) ≤ d^2 := by
  refine ⟨min (1/8) (min (d^2/(16+12*(p/2)^2)) (d^2/(16+12*(q/2)^2))),
    by positivity,min_le_left _ _,?_,?_⟩
  · exact (le_div_iff₀ (by positivity)).mp (min_le_of_right_le (min_le_left _ _))
  · exact (le_div_iff₀ (by positivity)).mp (min_le_of_right_le (min_le_right _ _))

theorem compare (h : Normalized σ Q) (hpq : p < q) :
    ∃ T : ℕ → Time, ∀ x : ℝ, ∀ᵐ F ∂(Q : Measure Passage),
      ∀ f g : Line, Sublinear (f-linearDrift p) → Sublinear (g-linearDrift q) →
        ∀ᶠ n in atTop,
          aligned x (update (T n) (f,F) x) ≤ aligned x (update (T n) (g,F) x) := by
  let d := (q-p)/8
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨ε,hε,he,he₁,he₂⟩ := precision p q hd
  obtain ⟨T,ht,hT⟩ := times h.shape hε
  obtain ⟨η,hη,hF⟩ := h.coercivity
  refine ⟨T,fun x => ?_⟩
  filter_upwards [h.field.reversal.quasiMeasurePreserving.ae hF,h.field.geometry,hT 0,hT x]
    with F hc hm h₀ hx f g hf hg
  have hl := localization hc hη hf
  have hr := localization hc hη hg
  have ha (y z : ℝ) (hy : ∀ᶠ n in atTop, Parabola (T n) ε y F)
      (hz : ∀ᶠ n in atTop, Parabola (T n) ε z F) :
      ∀ᶠ n in atTop, y ≤ z →
        Profiles.evolve (T n) (f,F) z - Profiles.evolve (T n) (f,F) y ≤
        Profiles.evolve (T n) (g,F) z - Profiles.evolve (T n) (g,F) y := by
    filter_upwards [concentrate hε he hd.le he₁ ht hz hf hl,
      concentrate hε he hd.le he₂ ht hy hg hr,ht.eventually_ge_atTop ((z-y)/(2*d))]
      with n hn hn' hyz he'
    obtain ⟨a,ha⟩ := ((hl (T n)).maximizes z).1
    obtain ⟨b,hb⟩ := ((hr (T n)).maximizes y).1
    exact increments hm.planar he' (hl _) (hr _) ha hb (distinguish (hn a ha) (hn' b hb)
      (by unfold d;linarith) ((div_le_iff₀' (by positivity)).mp hyz))
  filter_upwards [ha 0 x h₀ hx,ha x 0 hx h₀] with n hi hj
  apply aligned_order
  intro y hy z hz
  simp only [mem_insert_iff,mem_singleton_iff] at hy hz
  rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> first | exact hi | exact hj | simp

theorem aligned_shift (x v p : ℝ) :
    aligned x (v-p*x) = aligned x v - p*|x| := by
  unfold aligned
  split
  · rename_i hx
    rw [abs_of_neg hx];ring
  · rename_i hx
    rw [abs_of_nonneg (le_of_not_gt hx)]

end
end KPZ.Stationary
