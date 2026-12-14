module

public import KPZ.Short.Endpoint

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

theorem reaches_of_arrived {x : ℤ} {m k : ℕ} {ω : Slice} (hc : Consistent ω)
    (hs : ω ∉ Short.longPath 0 m) (ha : (point x k).arrived ω) {d : ℝ} (hd : d ≤ k) :
    Short.reaches 0 x d (ω (window 0 (10*m))) := by
  obtain ⟨B,w,p,e,s⟩ := ha
  obtain ⟨u,hu,eu,su⟩ := (show Leg (ω B) 0 x k from ⟨w,p,e,s⟩).mono
    (hc.sublist (Finset.subset_union_left (s₂ := window 0 (10*m))))
  have hl : u.length < 10*m := lt_of_not_ge (fun q => hs ⟨_,u,hu,q⟩)
  have hp := hu.localize (B := window 0 (10*m)) (fun i hi =>
    mem_window.mpr ((mem_window.mp hi).trans hl.le))
  rw [hc _ _ Finset.subset_union_right] at hp
  exact ⟨k, ⟨u,hp,eu,su⟩, hd⟩

theorem reaches_late {x : ℤ} {m k : ℕ} {u d : ℝ} (hu : 0 < u)
    (h : mu x k + u ≤ m) (hd : d ≤ k) :
    (historyLaw (window 0 (10*m)) m).real {r | ¬Short.reaches 0 x d r} ≤
      exp (-(u^2) / (4*m)) + exp (-(m:ℝ)) := by
  have ha := point_late m x k hu (by simpa using h)
  rw [NNReal.coe_natCast] at ha
  rw [← (clocks_in m (window 0 (10*m))).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add ha (Short.longPath_bound 0 m)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [clocks_consistent m] with ω hc
  intro hn
  by_cases hs : ω ∈ Short.longPath 0 m
  · exact Or.inr hs
  exact Or.inl (fun hh => hn (reaches_of_arrived hc hs hh hd))

theorem reaches_exponential {q δ : ℝ} (hq : q < 1) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℤ, |(x:ℝ)| ≤ q*m →
      (historyLaw (window 0 (10*m)) m).real {r | ¬Short.reaches 0 x (scoreShape x m-δ*m) r} ≤
        exp (-c*m) + exp (-(m:ℝ)) := by
  let a := min (δ/2) (1-q)
  have h₁ : a ≤ δ/2 := min_le_left _ _
  have h₂ : a ≤ 1-q := min_le_right _ _
  have ha : 0 < a := lt_min (by positivity) (sub_pos.mpr hq)
  let b := (1-q)*a/20
  have hb : 0 < b := div_pos (mul_pos (sub_pos.mpr hq) ha) (by norm_num)
  refine ⟨b^2/4,by positivity,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (2/δ)),ht.eventually (shapeError_eventually 66560 hb)]
      with m hm hm' he x hx
  have hp : 0 < (m:ℝ) := by linarith
  have hu := hx.trans (mul_lt_of_lt_one_left hp hq).le
  let k := ⌊scoreShape x m - a*m⌋₊
  have hk : (k:ℝ) ≤ scoreShape x m - a*m := Nat.floor_le
    (by linarith [mul_le_mul_of_nonneg_right h₂ hp.le,(scoreShape_spec hp hu).1])
  have hs : scoreShape x m-δ*m ≤ k := by
    have hz := Nat.lt_floor_add_one (scoreShape x m - a*m)
    change scoreShape x m - a*m < (k:ℝ) + 1 at hz
    linarith [mul_le_mul_of_nonneg_right h₁ hp.le,(div_le_iff₀ hδ).mp hm']
  have hlow : mu x k + b*m ≤ m := by
    have hch := chord_left hp hq hx (Nat.cast_nonneg k)
      (show 0 ≤ 2*b*m by positivity) (by
        apply le_trans _ (mul_le_mul_of_nonneg_left
          (show a*m ≤ scoreShape x m - (k:ℝ) by linarith) (sub_nonneg.mpr hq.le))
        have hl := mul_le_mul_of_nonneg_right speed_le_nine (show 0 ≤ 2*b*m by positivity)
        have hz : 0 ≤ b*m := by positivity
        unfold b at *
        linarith)
    linarith [score_mean_error hm hu (show (k:ℝ) ≤ scoreShape x m by
      linarith [mul_pos ha hp])]
  apply (reaches_late (mul_pos hb hp) hlow hs).trans
  rw [show -((b*m)^2)/(4*m) = -(b^2/4)*m by field_simp]

end
end KPZ.Road
