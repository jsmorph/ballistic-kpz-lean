module

public import KPZ.ReferenceCompact.Crude
public import KPZ.ReferenceShape.Optimizer

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}

theorem Window.upper (h : Window K X m j) (h' : Window K X (m+r) (k+j))
    (hD : 1 ≤ D) (hD' : D ≤ K*X) (hr : (r:ℝ) ≤ D^3)
    (hk : |(k:ℝ)-r/2| ≤ D^2) (hk' : r = 0 ∨ 0 ≤ k) (hu : 1 ≤ u) :
    Except field (14*exp (-u)) (fun z =>
      Reference.point z 0 (m+r) (k+j) - Reference.point z 0 m j ≤ margin K*u^3*D) := by
  have hv := zero_lt_one.trans_le hu
  have hc := margin_pos h.big
  have hd := zero_lt_one.trans_le hD
  have hp := exp_pos (-u)
  rcases le_total (K*u/X) (1/4096) with hs|hs
  · obtain ⟨T,ht,he,_⟩ := h.orientation hu hs
    have h₀ : u ≤ 17*K^3*u :=
      le_mul_of_one_le_left hv.le (by linarith only [one_le_pow₀ h.big (n := 3)])
    have h₁ := stationary_upper (h.near hD hD' hu ht 16 (by norm_num))
      hD (hu.trans h₀) hr hk hk'
    have h₂ := stationary_upper (h.near hD hD' hu ht (-16) (by norm_num))
      hD (hu.trans h₀) hr hk hk'
    have hh := upper_point h.feasible h'.feasible T.right_start T.left_start h₁ h₂
    apply (hh.imp fun z hz => hz.trans ?_).mono
    · linarith only [he,Real.exp_le_exp.mpr (neg_le_neg h₀)]
    unfold margin
    apply mul_le_mul_of_nonneg_right _ hd.le
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (show 2 ≤ 3 by decide))
      (show 0 ≤ K^6 by positivity),show 0 ≤ K^6*u^3 by positivity]
  have hh := (h.large hu hs).and (h'.large hu hs)
  refine (hh.mono (by linarith only [hp] : 2*exp (-u)+2*exp (-u) ≤ 14*exp (-u))).imp ?_
  rintro z ⟨h₁,h₂⟩
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hD)
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2]

theorem Window.spatial (h : Window K X m j) (h' : Window K X m k)
    (hD : 1 ≤ D) (hD' : D ≤ K*X) (hk : |(k:ℝ)-j| ≤ D^2) (hu : 1 ≤ u) :
    Except field (28*exp (-u)) (fun z =>
      |Reference.point z 0 m j - Reference.point z 0 m k| ≤ margin K*u^3*D) := by
  have hh {l i : ℤ} (ha : Window K X m i) (hb : Window K X m l)
      (hl : |(l:ℝ)-i| ≤ D^2) :
      Except field (14*exp (-u)) (fun z =>
        Reference.point z 0 m l - Reference.point z 0 m i ≤ margin K*u^3*D) := by
    simpa using ha.upper (r := 0) (k := l-i) (by simpa using hb) hD hD'
      (by have := zero_lt_one.trans_le hD;rw [Nat.cast_zero];positivity) (by simpa using hl) (Or.inl rfl) hu
  have he := (hh h h' hk).and (hh h' h (by rwa [abs_sub_comm]))
  rw [show 28*exp (-u) = 14*exp (-u)+14*exp (-u) by ring]
  apply he.imp
  rintro z ⟨ha,hb⟩
  exact abs_sub_le_iff.mpr ⟨hb,ha⟩

end
end KPZ.ReferenceCompact
