module

public import KPZ.Road.Route

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

variable {Λ M n k m : ℕ} {s w B C : ℝ} {j : ℤ} {f : Frame}

namespace Piece

def defect (p : Piece f j n) (Λ : ℕ) (ω : Inputs) :=
  p.chargeAt Λ ω - potential Λ (j+n,p.site ω (j+n)) ω.1 + potential Λ (j,p.site ω j) ω.1

def budget (p : Piece f j n) (Λ : ℕ) := ∫ ω, p.defect Λ ω ∂inputs Λ

theorem defect_integrable (p : Piece f j n) (Λ : ℕ) :
    Integrable (p.defect Λ) (inputs Λ) := by
  have hi (i : ℤ) (hi : j ≤ i) (hi' : i ≤ j+n) :
      Integrable (fun ω => potential Λ (i,p.site ω i) ω.1) (inputs Λ) :=
    (finite_choice (p.measurable i hi hi') (p.finite_sites hi hi')
      (g := fun x ω => potential Λ (i,x) ω.1)
      (fun _ => (measurable_potential _ _).comp measurable_fst)
      (fun _ => (bits_law Λ).integrable_comp_of_integrable (integrable_potential _ _))).2
  exact ((p.integrable Λ).sub (hi _ (by omega) le_rfl)).add (hi _ le_rfl (by omega))

theorem budget_join (p : Piece f j m) (q : Piece f (j+m) n)
    (he : ∀ ω, p.site ω (j+m) = q.site ω (j+m)) (Λ : ℕ) :
    (p.join q he).budget Λ = p.budget Λ + q.budget Λ := by
  unfold budget
  rw [← integral_add (p.defect_integrable Λ) (q.defect_integrable Λ)]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  simp only [defect,charge_join,Nat.cast_add,← add_assoc]
  rw [p.join_right q he _ (by omega),p.join_left q he _ (by omega),he]
  ring

theorem budget_periodize (p : Piece f 0 f.layers) (hf : 0 < f.layers)
    (hw : f.slope * f.layers = f.drift)
    (he : ∀ ω, p.site ω f.layers = p.site (shift f.period ω) 0 + f.drift)
    (hΛ : 0 < Λ) : (p.periodize hf hw he).mean Λ = p.budget Λ := by
  rw [← Rule.integral_defect_period _ hΛ 0]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  simp only [Rule.defectAt,Rule.chargeAt,Rule.mark,periodize,defect,chargeAt,zero_add,
    p.extend_agree hf he _ (show 0 ≤ (f.layers:ℤ) by omega) le_rfl,
    p.extend_agree hf he _ (le_refl 0) (by omega)]
  unfold travel
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [p.extend_agree hf he _ (by omega) (by omega),p.extend_agree hf he _ (by omega) (by omega)]

end Piece

def Span (Λ : ℕ) (f : Frame) (X : ℤ → Inputs → ℤ) (j : ℤ) (n : ℕ) (B : ℝ) : Prop :=
  ∃ p : Piece f j n, (∀ ω, p.site ω j = X j ω) ∧
    (∀ ω, p.site ω (j+n) = X (j+n) ω) ∧ p.budget Λ ≤ B

namespace Span

variable {X : ℤ → Inputs → ℤ}

theorem add (h : Span Λ f X j m B) (h' : Span Λ f X (j+m) n C) :
    Span Λ f X j (m+n) (B+C) := by
  obtain ⟨p,hp₀,hp₁,hp⟩ := h
  obtain ⟨q,hq₀,hq₁,hq⟩ := h'
  have he (ω) := (hp₁ ω).trans (hq₀ ω).symm
  refine ⟨p.join q he,fun ω => ?_,fun ω => ?_,?_⟩
  · rw [p.join_left q he _ (by omega),hp₀]
  · rw [p.join_right q he _ (by omega),Nat.cast_add,← add_assoc,hq₁]
  · rw [p.budget_join]
    exact add_le_add hp hq

theorem multiple (h : ∀ j, Span Λ f X j m B) (hk : 0 < k) (j : ℤ) :
    Span Λ f X j (k*m) (k*B) := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rcases k with _|k
    · simpa using h j
    rw [Nat.succ_mul (k+1) m,Nat.cast_succ (k+1),add_mul (↑(k+1):ℝ) 1 B,one_mul]
    exact (ih (by omega)).add (h _)

theorem price (hΛ : 0 < Λ) (hs : Parameters s M) (ha : Admissible M n w)
    (h : Span Λ (frame Λ s n w) X 0 (frame Λ s n w).layers B)
    (he : ∀ ω, X (frame Λ s n w).layers ω =
      X 0 (shift (frame Λ s n w).period ω) + (frame Λ s n w).drift) :
    Road.price Λ s n w ≤ B := by
  obtain ⟨p,hp,hq,hm⟩ := h
  have hp' : ∀ ω, p.site ω (frame Λ s n w).layers =
      p.site (shift (frame Λ s n w).period ω) 0 + (frame Λ s n w).drift := by
    intro ω
    simpa only [zero_add,he,hp] using hq ω
  have hl := frame_layers_pos hΛ hs ha
  apply (price_le hΛ (p.periodize hl (frame_winds hΛ hs ha) hp')).trans
  rw [p.budget_periodize _ _ _ hΛ]
  exact hm

end Span

end
end KPZ.Road
