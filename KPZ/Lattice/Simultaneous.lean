module

public import KPZ.Lattice.Range
public import KPZ.Lattice.Dyadic

@[expose] public section

namespace KPZ.Lattice

open MeasureTheory ProbabilityTheory Filter Penalty Real Set
noncomputable section

abbrev Class (R : ℕ) := Fin (R+1) × Fin (R+1)

def sites (R : ℕ) (i : Class R) (z : Point) (n : ℕ) :=
  (ball z n).filter fun y => residue R y = i

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {z : Point} {R : ℕ} {A B ε : ℝ}

def classWeight (Z : Point → Ω → ℝ) {R : ℕ} (i : Class R) (z : Point) (n : ℕ) (ω : Ω) :=
  maximum (sites R i z n) z n (fun y => Z y ω)

omit [MeasurableSpace Ω] in
theorem classWeight_mono (Z : Point → Ω → ℝ) (i : Class R) (z : Point) (ω : Ω) :
    Monotone fun n => classWeight Z i z n ω := by
  intro n m hnm
  apply maximum_le
  intro T ht h
  apply (h.mono hnm).le_maximum
  intro y hy
  exact Finset.mem_filter.mpr ⟨(h.mono hnm).subset_ball hy,(Finset.mem_filter.mp (ht hy)).2⟩

theorem classWeight_memLp (hZ : ∀ y, Measurable (Z y))
    (hb : ∀ y ω, Z y ω ∈ Icc 0 B) (i : Class R) (z : Point) (n : ℕ) :
    MemLp (classWeight Z i z n) 2 μ := by
  have hm : Measurable (classWeight Z i z n) := measurable_maximum (fun y _ => hZ y) _ _
  refine MemLp.of_bound hm.aestronglyMeasurable ((n+1)*B) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,classWeight,← reward_eq (fun y _ => hb y ω)]
  exact reward_bound ((hb z ω).1.trans (hb z ω).2) _

theorem RangeBound.eventual_classes (h : RangeBound μ Z R) (hZ : ∀ y, Measurable (Z y))
    (hb : ∀ y ω, Z y ω ∈ Icc 0 B) (ha : 0 ≤ A)
    (he : ∀ (i : Class R) n, ∫ ω, classWeight Z i z n ω ∂μ ≤ A*(n+1))
    (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ i : Class R, classWeight Z i z n ω ≤ (2*A+ε)*(n+1) := by
  obtain ⟨ω₀,_⟩ := (ae_of_all μ (fun _ => trivial)).exists
  have hB := (hb z ω₀).1.trans (hb z ω₀).2
  simp only [eventually_all]
  intro i
  apply eventual_upper (classWeight_memLp hZ hb i z) (V := B^2) _ ha (he i)
    (classWeight_mono Z i z) hε
  intro n
  exact (h.sublattice (ball z n) i).variance_maximum (fun y _ => hZ y) hB (fun y _ => hb y) z n

theorem RangeBound.eventual_lists (h : RangeBound μ Z R) (hZ : ∀ y, Measurable (Z y))
    (hb : ∀ y ω, Z y ω ∈ Icc 0 B) (ha : 0 ≤ A)
    (he : ∀ (i : Class R) n, ∫ ω, classWeight Z i z n ω ∂μ ≤ A*(n+1))
    (hε : 0 < ε) (b : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ L in atTop,
      bestList z L b (fun y => Z y ω) ≤ (4*b*(R+1)^2*A+ε)*(L+1) := by
  let δ := ε / (2*(b+1)*(R+1)^2)
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ : 2*b*(R+1)^2*δ ≤ ε := by
    rw [mul_comm _ δ]
    calc
      _ ≤ δ * (2*(b+1)*(R+1)^2) := by gcongr; linarith
      _ = _ := div_mul_cancel₀ _ (by positivity)
  filter_upwards [h.eventual_classes hZ hb ha he hd] with ω hω
  obtain ⟨N,hN⟩ := eventually_atTop.mp hω
  filter_upwards [eventually_ge_atTop N] with L hL
  have h₂ := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hN (2*L) (by omega) i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at h₂
  apply (bestList_le (fun y => (hb y ω).1)).trans
  apply (mul_le_mul_of_nonneg_left
    ((split_classes (residue R) _ _ _ _).trans h₂) (Nat.cast_nonneg b)).trans
  push_cast
  calc
    _ ≤ b*((R+1)*(R+1)*((2*A+δ)*(2*((L:ℝ)+1)))) := by gcongr; linarith
    _ = (4*b*(R+1)^2*A+2*b*(R+1)^2*δ)*(L+1) := by ring
    _ ≤ _ := by gcongr

theorem RangeBound.eventual_sparse (h : RangeBound μ Z R) (hZ : ∀ y, Measurable (Z y))
    (hb : ∀ y ω, Z y ω ∈ Icc 0 B)
    (hi : IntegrableOn (fun u => √(uniformTail μ Z u)) (Ioi 0))
    (hε : 0 < ε) (z : Point) (b : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ L in atTop, bestList z L b (fun y => Z y ω) ≤
      (48*b*(R+1)^2*(∫ u in Ioi (0:ℝ), √(uniformTail μ Z u))+ε)*(L+1) := by
  let I := ∫ u in Ioi (0:ℝ), √(uniformTail μ Z u)
  have hI : 0 ≤ I := integral_nonneg fun _ => sqrt_nonneg _
  have he (i : Class R) (n : ℕ) :
      ∫ ω, classWeight Z i z n ω ∂μ ≤ (12*I)*(n+1) := by
    have hp (u : ℝ) (_ : 0 < u) : 0 ≤ uniformTail μ Z u :=
      measureReal_nonneg.trans (le_uniformTail μ Z u z)
    exact (sparse_maximum (fun y _ => hZ y) hp (fun u _ =>
      (h.sublattice (ball z n) i).joint (fun y _ => le_uniformTail μ Z u y)) hi z n).2.trans_eq
      (by unfold I; ring)
  rw [show 48*b*((R:ℝ)+1)^2*I = 4*b*((R:ℝ)+1)^2*(12*I) by ring]
  exact h.eventual_lists hZ hb (by positivity) he hε b

end
end KPZ.Lattice
