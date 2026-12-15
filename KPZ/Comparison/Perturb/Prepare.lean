module

public import KPZ.Comparison.Perturb.Length

@[expose] public section

namespace KPZ.Comparison.Perturb

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape Motion

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}
  {V : Set ℝ} {s₀ t₀ Δ : ℝ} {X Y : ℤ}
  {κ : ℝ≥0} {m : ℕ}
  {a' d' : ℝ} {i' o' : ℤ}
  {J : ℝ}

structure Ready (A R U J : ℝ) (S : Set ℝ) (n h : ℝ≥0) (ρ : Timeline) : Prop where
  compact : 1 ≤ A
  size : 1 ≤ n
  cost : 1 ≤ R
  coherent : Coherent S ρ
  short : ∀ {a d : ℝ} {i o : ℤ}, Compact S n A a d i o → |passage a d i o ρ| ≤ R*beta n
  initial : ∀ {a d : ℝ} {i o : ℤ}, Compact S n A a d i o → Near n J i ∧ Near n J o
  old : ∀ {a d : ℝ} {i o : ℤ}, Compact S n A a d i o → h ≤ duration a d → R ≤ duration a d →
    reaches false (ρ (a,d)) i o
  change : ∀ {a d : ℝ} {i o : ℤ}, Slab S n a d → Near n J i ∨ Near n J o →
    h ≤ duration a d → R ≤ duration a d → |(o:ℝ)-i| ≤ (2*U+1)*spatialWidth (duration a d) →
    reaches false (ρ (a,d)) i o ∧ |passage a d i o ρ| ≤ R*beta (duration a d)
  move : ∀ {a d e f : ℝ} {i o j k : ℤ}, Problem S n A a d i o ρ →
    Portion S a d e f i o j k 0 ρ → h ≤ duration e f →
    |(k:ℝ)-j| ≤ U*spatialWidth (duration e f) ∧
    |passage e f j k ρ| ≤ R*beta (duration e f)

theorem prepare (hh : Endpoint.Hypotheses) (hq : Cone q) (hq' : 1/2 ≤ q)
    (he : ε ≤ 1) (hA : 1 ≤ A) (hC : 1 ≤ C) (hp : 1 ≤ p)
    (hD : 1 ≤ D) (hG : 0 ≤ G) :
    ∃ B F : ℝ, 1 ≤ B ∧ 1 ≤ F ∧ ∀ {S : Set ℝ} {n : ℝ≥0} {r : ℝ} {ρ : Timeline},
      Region q ε A C p H S n r ρ → Moving A D G S n r ρ → ∀ h : ℝ≥0, 1 ≤ h →
      Ready A (B*bracket n h r^F) (D*bracket n h r^G) (H*r^p) S n h ρ := by
  let M := max ((A+A)*A) (2*D+1)
  have hM : 1 ≤ M := (show 1 ≤ 2*D+1 by linarith).trans (le_max_right _ _)
  obtain ⟨L,P,hL,hP,h₀⟩ := long_price (A := A) (H := H) hh hq hq' he hC hp hM hG
  obtain ⟨E,Q,hE,hQ,h₁⟩ := compact_bound (H := H) hh hq hq' he hA hC hp
  let B := max L (max E D)
  let F := max P (max Q G)
  have hB : L ≤ B := le_max_left _ _
  have hF : P ≤ F := le_max_left _ _
  have hB' : E ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hF' : Q ≤ F := (le_max_left _ _).trans (le_max_right _ _)
  have hB'' : D ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hF'' : G ≤ F := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,F,hL.trans hB,hP.trans hF,?_⟩
  intro S n r ρ h hm t ht
  let Z := bracket n t r
  have hr : r ≤ Z := bracket_ge _ _ _
  have hz := h.tail.trans hr
  have hLt := power_mono hz (zero_le_one.trans hL) hB hF
  have hR := one_le_mul_of_one_le_of_one_le hL (one_le_rpow hz (zero_le_one.trans hP))
  have hv := one_le_rpow hz hG
  have ht' := zero_lt_one.trans_le ht
  have h₂ {a d : ℝ} :
      t ≤ duration a d → bracket n (duration a d) r ≤ Z := fun h₃ => bracket_mono ht' h₃ n r
  refine ⟨hA,h.horizon,hR.trans hLt,h.coherent,?_,fun hc => near_compact h hc,?_,?_,?_⟩
  · intro a d i o hc
    have h₃ := (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (zero_le_one.trans h.tail) hr hQ.le) hE.le).trans (power_mono hz hE.le hB' hF')
    exact (h₁ h hc).trans (mul_le_mul_of_nonneg_right h₃ (beta_pos n).le)
  · intro a d i o hc hu ht''
    have h₃ := hc.width hA (zero_lt_one.trans_le h.horizon)
    have h₄ : (A+A)*A ≤ M*Z^G := (le_max_left _ _).trans (le_mul_of_one_le_right
      (zero_le_one.trans hM) hv)
    exact (h₀ h hc.toSlab (.inl (near_compact h hc).1) (h₂ hu)
      (hLt.trans ht'') (h₃.trans (mul_le_mul_of_nonneg_right h₄
        (spatialWidth_pos hc.duration_pos).le))).1
  · intro a d i o hs hi hu h₃ hd
    have h₄ : 2*(D*Z^G)+1 ≤ M*Z^G := by
      linarith only [hv,mul_le_mul_of_nonneg_right (show 2*D+1 ≤ M from le_max_right _ _)
        (zero_le_one.trans hv)]
    obtain ⟨h₅,h₆⟩ := h₀ h hs hi (h₂ hu) (hLt.trans h₃)
      (hd.trans (mul_le_mul_of_nonneg_right h₄ (spatialWidth_pos hs.duration_pos).le))
    exact ⟨h₅,h₆.trans (mul_le_mul_of_nonneg_right hLt (beta_pos _).le)⟩
  intro a d e f i o j k hs hx hu
  obtain ⟨h₃,h₄⟩ := hm hs hx (Allowance.of_le h.horizon h.tail hs hx (beta_pos _).le)
  rw [show spanScale e f = duration e f from max_eq_right (ht.trans hu)] at h₃ h₄
  have h₅ := mul_le_mul_of_nonneg_left (rpow_le_rpow
    (zero_le_one.trans (h.tail.trans (bracket_ge n (duration e f) r)))
    (bracket_mono ht' hu n r) hG) (zero_le_one.trans hD)
  exact ⟨h₃.trans (mul_le_mul_of_nonneg_right h₅ (spatialWidth_pos (ht'.trans_le hu)).le),
    h₄.trans (mul_le_mul_of_nonneg_right (h₅.trans (power_mono hz
      (zero_le_one.trans hD) hB'' hF'')) (beta_pos _).le)⟩

end
end KPZ.Comparison.Perturb
