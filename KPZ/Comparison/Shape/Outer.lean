module

public import KPZ.Comparison.Shape.Variation

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}

theorem Cone.far_cost (hq : Cone q) (ht : 0 < t) (hz : q*t ≤ |z|) :
    loss q*t ≤ bill q t z := by
  have hp := NNReal.coe_pos.mpr ht
  have hw : |q| ≤ |z/t| := by rw [abs_of_pos hq.pos,abs_div,abs_of_pos hp,le_div_iff₀ hp]; exact hz
  have hh := hq.monotone hw
  rw [inside (abs_of_pos hq.pos).le] at hh
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hh hp.le

theorem Cone.margin (hq : Cone q) (hw : WindowTail) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ≥0, 0 < t → ∀ i : ℤ, q*t ≤ |(i:ℝ)| → ∀ k : ℕ,
      speed*t - (1-ε)*bill q t i ≤ k → (t:ℝ)+δ*t ≤ mu i k := by
  let δ := ε*loss q/(speed+incline q)
  have hd := hw.loss_pos hq.pos hq.lt.le
  have hp := add_pos_of_pos_of_nonneg speed_pos hq.incline_nonneg
  have hδ : 0 < δ := div_pos (mul_pos hε hd) hp
  refine ⟨δ,hδ,?_⟩
  intro t ht i hi k hk
  obtain ⟨p,hp',he⟩ := hq.bill_line (NNReal.coe_pos.mpr ht) i
  have h₀ : dual p ≤ speed+incline q := by
    have h := dual_lipschitz p 0
    rw [dual_zero,sub_zero] at h
    linarith only [hp',sub_le_iff_le_add.mp ((le_abs_self _).trans h)]
  have h₁ : dual p*δ ≤ ε*loss q :=
    (mul_le_mul_of_nonneg_right h₀ hδ.le).trans_eq (mul_div_cancel₀ _ hp.ne')
  have h₂ := (dual_bound p i (Nat.cast_nonneg k)).trans
    (mul_le_mul_of_nonneg_left (shape_le_mu i k) (dual_pos p).le)
  apply le_of_mul_le_mul_left _ (dual_pos p)
  linarith only [hk,he,h₂,mul_le_mul_of_nonneg_right h₁ t.coe_nonneg,
    mul_le_mul_of_nonneg_left (hq.far_cost ht hi) hε.le]

def Outer (q ε : ℝ) (t : ℝ≥0) (i j : ℤ) (ω : Slice) :=
  (|(j:ℝ)-i| ≤ q*t → passageScore i j ω ≠ ⊥) ∧
  (q*t < |(j:ℝ)-i| → passageScore i j ω ≠ ⊥ → (1-ε)*bill q t ((j:ℝ)-i) ≤ Q0 t i j ω)

theorem Cone.outer (hq : Cone q) (hw : WindowTail) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ≥0, 0 < t → ∀ i j : ℤ,
      Except (clocks t) (exp (-c*t)) (Outer q ε t i j) := by
  obtain ⟨δ,hδ,hm⟩ := hq.margin hw hε
  let c := min (reachRate q) (δ^2/(4*(1+2*δ)))
  have hc := reachRate_pos hq.lt
  refine ⟨c,by unfold c; positivity,?_⟩
  intro t ht i j
  have ht' := NNReal.coe_pos.mpr ht
  rcases le_or_gt |(j:ℝ)-i| (q*t) with hz|hz
  · have hh : Except (clocks t) (exp (-(reachRate q)*t)) (fun ω => passageScore i j ω ≠ ⊥) := by
      simpa [Endpoint.Except] using inaccessible_le ht hq.lt hz
    apply (hh.mono (exp_monotone (mul_le_mul_of_nonneg_right (neg_le_neg
      (show c ≤ reachRate q from min_le_left _ _)) ht'.le))).imp
    exact fun _ h => ⟨fun _ => h,fun e => (hz.not_gt e).elim⟩
  · let k := ⌈speed*t-(1-ε)*bill q t ((j:ℝ)-i)⌉₊
    have h₀ : (t:ℝ)+δ*t ≤ mu (j-i) k := hm t ht (j-i) (by rw [Int.cast_sub]; exact hz.le)
      k (by rw [Int.cast_sub]; exact Nat.le_ceil _)
    have h₁ := point_early t (j-i) k (mul_pos hδ ht') h₀
    have h₂ : -(δ*(t:ℝ))^2/(4*(t+2*(δ*t))) = -(δ^2/(4*(1+2*δ)))*t := by
      rw [show (t:ℝ)+2*(δ*t) = t*(1+2*δ) by ring]
      field_simp
    rw [h₂] at h₁
    have h₃ : Except (clocks t) (exp (-c*t)) (fun ω => ¬ (point (j-i) k).arrived ω) := by
      have h₃ := h₁.trans (exp_monotone (mul_le_mul_of_nonneg_right (neg_le_neg
        (show c ≤ δ^2/(4*(1+2*δ)) from min_le_right _ _)) ht'.le))
      simpa [Endpoint.Except,arrival] using h₃
    apply (h₃.pull (fromSiteAt_law i t)).eventually
    filter_upwards [(fromSiteAt_law i t).quasiMeasurePreserving.ae (finite_depth t)] with ω hd
    intro he
    refine ⟨fun h => (hz.not_ge h).elim,?_⟩
    intro _ hg
    obtain ⟨l,hl⟩ := WithBot.ne_bot_iff_exists.mp hg
    rw [Q0,score0_eq hl.symm]
    by_contra! h
    apply he
    rw [point_score (hd _),fromSiteAt,score_shift,zero_add,sub_add_cancel,← hl]
    exact WithBot.coe_le_coe.mpr (Nat.ceil_le.mpr (by linarith))

end
end KPZ.Comparison.Shape
