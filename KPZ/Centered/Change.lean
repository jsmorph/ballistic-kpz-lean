module

public import KPZ.Centered.Cuts
public import KPZ.Centered.Exponential

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Barrier PressureBlocks

variable {n : ℕ} {s t : ℝ≥0} {y : ℤ} {C D E v H R M : ℝ} {ω ν : Sample n} {P : Track}

def jump (P : Track) (i : ℕ) := P.site (i+1)-P.site i

theorem Good.sum (h : Layout n s t y C D v H R) (g : Good n s t y C D E v H ω)
    (p : Optimal n s t y ω P) :
    ∑ i : Fin n, (reference s (jump P i) + beta s) ≤ R := by
  obtain ⟨A,hp⟩ := p.trip
  have hc := zero_le_one.trans h.constant
  calc
    _ ≤ ∑ i : Fin n, (C*(adjusted P s i (i.val+1)+C*v*beta s) + beta s) := by
      refine Finset.sum_le_sum fun i _ => add_le_add ?_ le_rfl
      obtain ⟨hr,hl⟩ := adjusted_step hp s i (g.finite i _)
      exact (g.lower i _ _ (g.location h p i i.isLt.le) hr).trans
        (mul_le_mul_of_nonneg_left (add_le_add hl le_rfl) hc)
    _ = C*(adjusted P s 0 n+n*(C*v*beta s))+n*beta s := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,adjusted_sum]
      simp
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (p.value.trans g.bound) le_rfl) hc) le_rfl).trans h.total

theorem Good.short (h : Layout n s t y C D v H R) (g : Good n s t y C D E v H ω)
    (p : Optimal n s t y ω P) (i : Fin n) :
    |(P.site (i.val+1):ℝ)-P.site i| ≤ s/2 := by
  have h₁ (j : Fin n) := (B_nonneg _ _).trans (reference_lower s (jump P j))
  have h₂ := (Finset.single_le_sum (f := fun j : Fin n => reference s (jump P j) + beta s)
    (fun j _ => add_nonneg (h₁ j) (beta_pos s).le) (Finset.mem_univ i)).trans (g.sum h p)
  have h₃ := h.short le_rfl ((le_add_of_nonneg_right (beta_pos s).le).trans h₂)
  simpa only [jump,Int.cast_sub] using h₃

theorem Good.changed (h : Layout n s t y C D v H R) (g : Good n s t y C D E v H ω)
    (p : Optimal n s t y ω P) (i : Fin n) (g' : Good n s t y C D E v H ν)
    (he : ∀ j, j ≠ i → ν j = ω j) :
    Q0 t 0 y (slab 0 n ν) - Q0 t 0 y (slab 0 n ω) ≤ 2*E*unitCost s (jump P i) := by
  obtain ⟨A,hp⟩ := p.trip
  have hl := g.location h p i i.isLt.le
  have hr := g.location h p (i.val+1) i.isLt
  have hu := g.short h p i
  have h₀ := g.pairs i _ _ hl hr hu
  have h₁ := g'.pairs i _ _ hl hr hu
  have h₂ := resampled_track g'.coherent (g'.depths n le_rfl) hp p.start p.finish h.partition
    i he h₁.1
  have h₃ := (adjusted_step hp s i (g.finite i _)).2
  unfold jump
  linarith only [p.value,h₂,h₃,(abs_le.mp h₀.2).1,(abs_le.mp h₁.2).2]

theorem Good.budget (h : Layout n s t y C D v H R) (hM : (2*E)^2 * beta s * R ≤ M^2)
    {G : Set (Sample n)} (hG : ∀ ω ∈ G, Good n s t y C D E v H ω) :
    Budget (fun ω => Q0 t 0 y (slab 0 n ω)) G M := by
  intro ω hω
  have g := hG ω hω
  obtain ⟨P,hp⟩ := g.optimal h
  refine ⟨fun i => 2*E*unitCost s (jump P i),?_,fun i ν hν => g.changed h hp i (hG ν hν)⟩
  apply le_trans _ hM
  apply le_trans _ (mul_le_mul_of_nonneg_left (g.sum h hp)
    (mul_nonneg (sq_nonneg (2*E)) (beta_pos s).le))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_pow,unit_sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (reference_lower _ _) le_rfl) (beta_pos s).le) (sq_nonneg _)

end
end KPZ.Centered
