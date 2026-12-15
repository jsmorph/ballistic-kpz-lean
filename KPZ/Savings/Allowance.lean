module

public import KPZ.Savings.Collisions

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice
noncomputable section

open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {D L : ℕ} {k z : Point} {A B M : ℝ}

variable {C : ℝ} {e : Point ≃ Point} {x : Point}

def allowance (Z : Point → Ω → ℝ) (D : ℕ) (A : ℝ) (z : Point) (L : ℕ)
    (e : Point ≃ Point) (x : Point) (n : ℕ) (ω : Ω) :=
  greedy x n (fun y => Z (e.symm y) ω) + collisions Z D A z L ω

omit [MeasurableSpace Ω] in
theorem sum_allowance {S : Finset Point} (h : Tour z L S) (hA : 0 ≤ A)
    (ω : Ω) (hn : ∀ y, 0 ≤ Z y ω) {n : ℕ}
    (ht : Tour x n ((retained D (fun y => Z y ω) S).image e)) :
    ∑ y ∈ S, Lattice.high A (Z y ω) ≤ allowance Z D A z L e x n ω := by
  apply (thin h hn hA D).trans
  apply add_le_add _ le_rfl
  have hu := ht.le_maximum ht.subset_ball (fun y => Z (e.symm y) ω)
  rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)] at hu
  simpa only [greedy,Equiv.symm_apply_apply] using hu

theorem Grid.allowance_mean (h : Grid μ Z B C M) (hA : 0 < A) (D : ℕ) (z : Point) (L : ℕ)
    (e : Point ≃ Point) (x : Point) (n : ℕ) :
    Integrable (allowance Z D A z L e x n) μ ∧
      ∫ ω, allowance Z D A z L e x n ω ∂μ ≤ C*(n+1) + collisionRate D M * (L+1) / A := by
  obtain ⟨hi,hu⟩ := collisions_mean h.independent h.measurable h.tail hA D z L
  have he := h.integrable e.symm x n
  refine ⟨he.add hi,?_⟩
  unfold allowance
  rw [integral_add he hi]
  exact add_le_add (h.mean e.symm x n) hu

theorem greedy_mono (z : Point) {m n : ℕ} (hm : m ≤ n) (f : Point → ℝ) :
    greedy z m f ≤ greedy z n f := by
  apply maximum_le
  exact fun _ _ h => (h.mono hm).le_maximum (h.mono hm).subset_ball _

theorem Grid.allowance_eventual (h : Grid μ Z B C M) (hA : 0 < A) (D : ℕ) (z : Point)
    (e : Point ≃ Point) (x : Point) :
    ∀ᵐ ω ∂μ, ∀ᶠ L : ℕ in atTop, ∀ n : ℕ,
      allowance Z D A z L e x n ω ≤ 3*C*(n+1) + (collisionRate D M+1)*(L+1)/A := by
  filter_upwards [h.eventual e.symm x,h.collisions_eventual hA D z] with ω he hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have hc := h.positive
  filter_upwards [hh,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (3*C*N*A))] with L hl hL
  intro n
  have ha := (greedy_mono x (le_max_left n N) _).trans (hN (max n N) (le_max_right _ _))
  have hb : ((max n N:ℕ):ℝ) ≤ (n:ℝ)+N := by exact_mod_cast (show max n N ≤ n+N by omega)
  have ht : 3*C*N ≤ (L+1:ℝ)/A := (le_div_iff₀ hA).mpr (by linarith)
  apply (add_le_add ha hl).trans
  rw [show (collisionRate D M+1)*((L:ℝ)+1)/A =
    collisionRate D M*(L+1)/A+(L+1)/A by ring]
  linarith [mul_le_mul_of_nonneg_left hb hc.le]

end
end KPZ.Savings
