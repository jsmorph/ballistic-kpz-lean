module

public import KPZ.Exchange.Compose
public import KPZ.Exchange.Conditional
public import KPZ.Exchange.Integrals
public import KPZ.Flat.Telescope

@[expose] public section

namespace KPZ.Exchange

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ : LineLaw} {P Q R : FieldLaw} {n m : ℕ} {s t r : Time}
  {p q y x z u δ D : ℝ} {f g : Line} {F G : Passage} {w : Pair}

open Flat (Double)
open TiltLaw (advance more)
variable {h : ℝ} {v : Double}

def statistic (σ : LineLaw) (P Q : FieldLaw) (p y a : Fin n → ℝ) (b : Line → ℝ) (s t : Time) :=
  ∫ v, probe a b (blend s t p y v) ∂((σ.prod Q).prod P : Measure Double)

private theorem from_time {U : ℝ} (hU : 1 ≤ U) (hm : 0 < m) (hr : r.val ≤ 1/U^(m*3)) :
    ∃ u : ℝ, U ≤ u ∧ r.val = (1/u^m)^3 := by
  have h₀ : 0 < r.val := r.property
  let u := (1/r.val)^(1/((m*3:ℕ):ℝ))
  have hu : 0 < u := by unfold u; positivity
  have he : u^(m*3) = 1/r.val := by
    unfold u
    rw [← rpow_mul_natCast (by positivity),one_div_mul_cancel (by positivity),rpow_one]
  refine ⟨u,?_,?_⟩
  · apply (pow_le_pow_iff_left₀ (zero_le_one.trans hU) hu.le
      (show m*3 ≠ 0 by positivity)).mp
    rw [he]
    simpa only [one_div_one_div] using one_div_le_one_div_of_le h₀ hr
  rw [div_pow,one_pow,← pow_mul,he,one_div_one_div]

private theorem step_factor (n m : ℕ) (A : ℝ) (hu : 0 < u) :
    2*(n*(1/u^(m+5))*(A*(u*(1/u^m)/2))^2 + n*(4*(1/u^(3*m+3)))*(2+n*2)) =
      (2*(n*(A/2)^2 + n*4*(2+n*2))/u^3) * (1/u^m)^3 := by
  rw [pow_add,pow_add,mul_comm 3 m,pow_mul]
  field_simp

theorem estimate (hp : Normalized σ P) (hq : Normalized σ Q) (hs : Flat.Growth σ)
    (ha : Transition.Agreement σ P Q r)
    (p y a : Fin n → ℝ) {b : Line → ℝ} (hb : Measurable b)
    {d e : ℝ} (hl : Except ((σ.prod Q).prod P : Measure Double) d (Aligned s t p y q u h))
    (h₁ : Except (((σ.prod Q).prod P).prod P : Measure (Double × Passage)) e
      (Sound s r t p y q u h))
    (h₂ : Except (((σ.prod Q).prod P).prod Q : Measure (Double × Passage)) e
      (Sound s r t p y q u h)) :
    ‖statistic σ P Q p y a b s (more r t) - statistic σ P Q p y a b (more s r) t‖ ≤
      2*(d*((∑ i, |a i|)*(u*h/2))^2 + e*(2+n*2)) := by
  have hm := measurable_probe a hb
  let X := probe a b ∘ inserted s r t p y
  have hi (R : FieldLaw) :
      Integrable X (((σ.prod Q).prod P).prod R : Measure (Double × Passage)) :=
    Integrable.of_bound (hm.comp (measurable_inserted _ _ _ _ _)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => (norm_test _ _ _).le)
  have hd := comparison (P := (P : Measure Passage)) (Q := (Q : Measure Passage))
    hl h₁ h₂ (sq_nonneg _) (show (0:ℝ) ≤ 2+n*2 by positivity) (hi P) (hi Q)
    (conditional hp hq hs ha s t p y a b q u h)
  have he := ((suffix_law hq hp s r t p y).comp hm).integral_eq
  have hf := ((prefix_law hq P s r t p y).comp hm).integral_eq
  exact (congrArg norm (congrArg₂ (· - ·) he hf)).trans_le hd

theorem small_step (hp : Normalized σ P) (hq : Normalized σ Q) (hs : Flat.Growth σ)
    (ha : ∀ r, Transition.Agreement σ P Q r) (h : JointLaw.BranchBound σ Q P)
    (p y a : Fin n → ℝ) {b : Line → ℝ} (hb : Measurable b) :
    Flat.SmallStep (statistic σ P Q p y a b) := by
  intro L T hL ε hε
  let M := max L T
  have hM := le_max_left L T
  let V : ℝ≥0 := ⟨M,(hL.trans_le hM).le⟩
  obtain ⟨q,hq'⟩ := (finite_range p).bddAbove
  obtain ⟨m,hm,hm'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (aligned h hL hM p y q (fun i => hq' (mem_range_self i)))).exists
  let C := 2*((n:ℝ)*((∑ i, |a i|)/2)^2 + n*4*(2+n*2))
  have hn : Tendsto (fun u : ℝ => C/u^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 3 ≠ 0))
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    ((hn.eventually (gt_mem_nhds hε)).and (hm'.and
      ((sound hp hq hp V p y q m).and (sound hp hq hq V p y q m)))))
  have hu₀ := (hU U le_rfl).1
  have hu₁ := zero_lt_one.trans_le hu₀
  refine ⟨1/U^(m*3),by positivity,fun r s t hr hs' ht' => ?_⟩
  obtain ⟨u,hu,he⟩ := from_time hu₀ hm hr
  obtain ⟨_,hc,hl,h₁,h₂⟩ := hU u hu
  have hx := ht'.2.trans (le_max_right L T)
  have hy := hs'.2.trans (le_max_right L T)
  rw [show more r s = more s r by exact Subtype.ext (add_comm _ _)]
  apply (estimate hp hq hs (ha r) p y a hb
    (hl s t ⟨hs'.1,hy⟩ ⟨ht'.1,hx⟩) (h₁ s r t he hx) (h₂ s r t he hx)).trans
  rw [step_factor _ _ _ (hu₁.trans_le hu),← he]
  exact mul_le_mul_of_nonneg_right (le_of_lt hc) r.property.le

end

end KPZ.Exchange
