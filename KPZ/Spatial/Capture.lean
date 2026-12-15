module

public import KPZ.Range.Theorem
public import KPZ.Fields.WideWindow
public import KPZ.Fields.TileProbability

@[expose] public section

namespace KPZ.Spatial

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Comparison.Endpoint
variable {s : ℝ≥0} {D q C p u L H : ℝ} {ω ω' : Slice} {i j z : ℤ} {B : Box}

def Captured (s : ℝ≥0) (L H : ℝ) (ω : Slice) : Prop :=
  (∀ x, FiniteDepth ω x) ∧ ∀ i j : ℤ, |(i:ℝ)| ≤ spatialWidth s → |(j:ℝ)| ≤ L*spatialWidth s →
    ∀ B : Box, (∀ k : ℤ, |(k:ℝ)| ≤ H*spatialWidth s → k ∈ B) →
      ∃ l, Leg (ω B) i j l ∧ Q0 s i j ω = speed*s-l

private theorem compare (h : Captured s L H ω) (hd : FiniteDepth ω' i)
    (hi : |(i:ℝ)| ≤ spatialWidth s) (hj : |(j:ℝ)| ≤ L*spatialWidth s)
    (hB : ∀ k : ℤ, |(k:ℝ)| ≤ H*spatialWidth s → k ∈ B) (he : ω B = ω' B) :
    Q0 s i j ω' ≤ Q0 s i j ω := by
  obtain ⟨l,hl,hq⟩ := h.2 i j hi hj B hB
  rw [he] at hl
  obtain ⟨m,hm,hm'⟩ := Intervals.score_above ((Reversal.score_threshold hd).mpr ⟨B,hl⟩)
  rw [hq,Q0,score0_eq hm]
  exact sub_le_sub_left (Nat.cast_le.mpr hm') _

def CapturedAt (s : ℝ≥0) (L H : ℝ) (z : ℤ) (ω : Slice) :=
  Captured s L H (relabel (Equiv.addRight z) ω)

theorem CapturedAt.eq (h : CapturedAt s L H z ω) (h' : CapturedAt s L H z ω')
    (hi : |(i:ℝ)-z| ≤ spatialWidth s) (hj : |(j:ℝ)-z| ≤ L*spatialWidth s)
    (hB : ∀ k : ℤ, |(k:ℝ)-z| ≤ H*spatialWidth s → k ∈ B) (he : ω B = ω' B) :
    Q0 s i j ω = Q0 s i j ω' := by
  let e := Equiv.addRight z
  let U := (boxes e).symm B
  have hb : ∀ k : ℤ, |(k:ℝ)| ≤ H*spatialWidth s → k ∈ U := by
    intro k hk
    have hu : k+z ∈ B := hB _ (by simpa)
    simpa [U,e,boxes,Finset.mem_map_equiv] using hu
  have hf : relabel e ω U = relabel e ω' U := by simp [relabel,U,he]
  rw [← Int.cast_sub] at hi hj
  have hh := le_antisymm (compare h' (h.1 _) hi hj hb hf.symm) (compare h (h'.1 _) hi hj hb hf)
  simpa [e,Q0_shift] using hh

private theorem bound {A a G g : ℝ} (hA : 1 ≤ A) (ha : 1 ≤ a) (hG : 0 < G)
    (hu : 1 ≤ u) {r : ℝ} (hr : r ≤ G*u^g) :
    A*(1+r+A*u^a) ≤ A*(1+G+A)*u^max a g := by
  have hm := one_le_rpow hu (zero_le_one.trans (ha.trans (le_max_left a g)))
  have h₁ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hu (le_max_left a g))
    (zero_le_one.trans hA)
  have h₂ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hu (le_max_right a g)) hG.le
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA)
  linarith only [hm,h₁,h₂,hr]

theorem capture (hD : 1 ≤ D) (hq : 1 ≤ q) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ u : ℝ, 1 ≤ u → ∀ᶠ s : ℝ≥0 in atTop,
      ∀ z : ℤ, Except (clocks s) (C*exp (-u)) (CapturedAt s (D*u^q) (C*u^p) z) := by
  obtain ⟨A,a,hA,ha,h⟩ := Range.safe
  obtain ⟨G,g,δ,hG,_,hδ,hw⟩ := window_bounds angular_contraction Centered.tail beta_growth hD
    (zero_le_one.trans hq)
  let C := A*(1+G+A) + (A+G)
  have hA' := zero_lt_one.trans_le hA
  have hC : A+G ≤ C := le_add_of_nonneg_left (by positivity)
  have hC' : A*(1+G+A) ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,max a g,by linarith only [hA,hG,hC],ha.trans (le_max_left _ _),fun u hu => ?_⟩
  have hu' := zero_lt_one.trans_le hu
  have h₀ := (tendsto_rpow_atTop hδ).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [hw,h₀.eventually_ge_atTop u,eventually_ge_atTop 1] with s h₁ h₂ hs z
  have hh : Except (clocks s) (G*exp (-u))
      (Window s (D*u^q*spatialWidth s) (G*beta s*u^g)) := h₁ _ hu h₂
  have he := ((h s hs u hu).and hh).mono (d := C*exp (-u))
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hC (exp_pos _).le)
  have he' : Except (clocks s) (C*exp (-u)) (Captured s (D*u^q) (C*u^max a g)) := by
    have hs' := spatialWidth_pos (zero_lt_one.trans_le hs)
    have hb := beta_pos s
    apply he.eventually
    filter_upwards [finite_depth s] with ω hd hω
    refine ⟨hd,fun i j hi hj B hB => ?_⟩
    have hi' := hi.trans (le_mul_of_one_le_left hs'.le
      (one_le_mul_of_one_le_of_one_le hD (one_le_rpow hu (zero_le_one.trans hq))))
    obtain ⟨hp,hQ⟩ := hω.2 i j hi' hj
    have hr : Q0 s i j ω / beta s ≤ G*u^g := (div_le_iff₀ hb).mpr
      (((le_abs_self _).trans hQ).trans_eq (by ring))
    have hR := (bound hA ha hG hu hr).trans (mul_le_mul_of_nonneg_right hC' (by positivity))
    exact (hω.1 i j hi hp).2 B fun k hk => hB k (hk.trans (mul_le_mul_of_nonneg_right hR hs'.le))
  exact he'.pull (relabel_clocks (Equiv.addRight z) s)

end
end KPZ.Spatial
