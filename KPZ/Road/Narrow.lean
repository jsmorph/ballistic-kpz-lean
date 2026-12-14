module

public import KPZ.Road.Place
public import KPZ.Road.Span

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

/-- Sufficient room in a new frame for a change of slope over k old periods. -/
structure Narrow (f g : Frame) (k : ℕ) : Prop where
  radius : 1 ≤ f.radius
  drift : 2*f.radius ≤ f.drift
  winds : f.slope*(f.layers:ℝ) = f.drift
  speeds : 0 ≤ g.slope ∧ g.slope ≤ f.slope
  gap : g.slope*(↑(k*f.layers):ℝ) ≤ k*f.drift-4*f.drift
  time : f.time ≤ g.time
  tracks : f.radius + 4*k*f.drift ≤ g.radius
  space : 10*f.space + 4*k*f.drift ≤ 10*g.space

namespace Narrow

variable {f g : Frame} {k Λ : ℕ} {a : Point} {j i : ℤ}
variable (h : Narrow f g k)

include h

theorem width : (1:ℝ) ≤ f.drift := by linarith [h.radius,h.drift]

theorem length : (4:ℝ)*f.drift ≤ k*f.drift := by
  linarith [h.gap,mul_nonneg h.speeds.1 (Nat.cast_nonneg (α := ℝ) (k*f.layers))]

theorem run : f.slope*(↑(k*f.layers):ℝ) = k*f.drift := by
  rw [Nat.cast_mul,mul_left_comm,h.winds]

theorem align {t : Frame} (hs : |t.slope| ≤ f.slope)
    (ha : j ≤ a.1) (hb : a.1 ≤ j+↑(k*f.layers))
    (hc : |(a.2:ℝ)-g.slope*a.1| ≤ (f.drift:ℝ)+1)
    (hi : j ≤ i) (hi' : i ≤ j+↑(k*f.layers)) :
    |t.line a i - g.slope*i| ≤ 4*k*f.drift := by
  have hl : |(i:ℝ)-a.1| ≤ (↑(k*f.layers):ℝ) := by
    rw [← Int.cast_sub,← Int.cast_abs]
    exact_mod_cast (show |i-a.1| ≤ (↑(k*f.layers):ℤ) by rw [abs_le]; omega)
  have ht : |t.slope-g.slope| ≤ 2*f.slope := by
    rw [abs_le]
    constructor <;> linarith [h.speeds.1,h.speeds.2,(abs_le.mp hs).1,(abs_le.mp hs).2]
  have hh := mul_le_mul ht hl (abs_nonneg _)
    (show 0 ≤ 2*f.slope by linarith [h.speeds.1,h.speeds.2])
  rw [Frame.line,show t.slope*((i:ℝ)-a.1)+a.2-g.slope*i =
    (t.slope-g.slope)*((i:ℝ)-a.1)+((a.2:ℝ)-g.slope*a.1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith [h.width,h.length,h.run]

theorem positive_fits (r : Rule f) {l : ℤ} (ha : j ≤ l) (hb : l ≤ j+↑(k*f.layers)) :
    (r.atPoint (g.anchor l)).Fits g j (k*f.layers) := by
  apply r.atPoint_fits h.time h.tracks h.space
  intro i hi hi'
  apply h.align (a := g.anchor l) _ ha hb _ hi hi'
  · rw [abs_of_nonneg (h.speeds.1.trans h.speeds.2)]
  · exact (g.anchor_err l).trans (by linarith [h.width])

omit h in
def upper (f g : Frame) (j : ℤ) : Point := (j,(g.anchor j).2+f.drift)

theorem negative_fits (r : Rule f) (j : ℤ) :
    (r.flip.atPoint (upper f g j)).Fits g j (k*f.layers) := by
  apply r.flip.atPoint_fits h.time h.tracks h.space
  intro i hi hi'
  apply h.align (a := upper f g j) _ le_rfl _ _ hi hi'
  · simp [Frame.flip,abs_of_nonneg (h.speeds.1.trans h.speeds.2)]
  · simp [upper]; positivity
  · simp only [upper,Int.cast_add,abs_le]
    obtain ⟨hl,hu⟩ := abs_le.mp (g.anchor_err j)
    constructor <;> linarith [h.width]

theorem first (r : Rule f) (j : ℤ) (ω : Inputs) :
    let l := j+↑(k*f.layers)
    (r.atPoint (g.anchor l)).site ω j ≤ (r.atPoint (g.anchor j)).site ω j ∧
    (r.atPoint (g.anchor j)).site ω j ≤ (r.flip.atPoint (upper f g j)).site ω j := by
  let l := j+↑(k*f.layers)
  have hl : (l:ℝ) = (j:ℝ)+↑(k*f.layers) := by simp [l]
  have h₁ := abs_le.mp (r.atPoint_tracks (g.anchor j) ω j)
  have h₂ := abs_le.mp (r.atPoint_tracks (g.anchor l) ω j)
  have h₃ := abs_le.mp (r.flip.atPoint_tracks (upper f g j) ω j)
  have h₄ := abs_le.mp (g.anchor_err l)
  have h₅ := abs_le.mp (g.anchor_err j)
  have he : ∀ i, (g.anchor i).1 = i := fun _ => rfl
  simp only [Frame.line,Frame.flip,upper,he,sub_self,mul_zero,zero_add,Int.cast_add,hl] at h₁ h₂ h₃ h₄
  constructor
  · apply (Int.cast_le (R := ℝ)).mp
    linarith only [h₁.1,h₂.2,h₄.2,h₅.1,h.gap,h.run,h.drift,h.width]
  · apply (Int.cast_le (R := ℝ)).mp
    unfold upper
    linarith! only [h₁.2,h₃.1,h.drift]

theorem last (r : Rule f) (j : ℤ) (ω : Inputs) :
    let l := j+↑(k*f.layers)
    (r.flip.atPoint (upper f g j)).site ω l ≤ (r.atPoint (g.anchor l)).site ω l := by
  let l := j+↑(k*f.layers)
  have hl : (l:ℝ) = (j:ℝ)+↑(k*f.layers) := by simp [l]
  have h₁ := abs_le.mp (r.atPoint_tracks (g.anchor l) ω l)
  have h₂ := abs_le.mp (r.flip.atPoint_tracks (upper f g j) ω l)
  have h₃ := abs_le.mp (g.anchor_err l)
  have h₄ := abs_le.mp (g.anchor_err j)
  have he : ∀ i, (g.anchor i).1 = i := fun _ => rfl
  simp only [Frame.line,Frame.flip,upper,he,hl,sub_self,mul_zero,zero_add,Int.cast_add] at h₁ h₂ h₃
  apply (Int.cast_le (R := ℝ)).mp
  unfold upper
  linarith! only [h₁.1,h₂.2,h₃.1,h₄.2,h.length,h.run,h.drift,h.width,
    mul_nonneg h.speeds.1 (Nat.cast_nonneg (α := ℝ) (k*f.layers))]

theorem span (r : Rule f) (hΛ : 0 < Λ) (j : ℤ) :
    Span Λ g (r.anchorSite g) j (k*f.layers) (3*k*r.mean Λ) := by
  let l := j+↑(k*f.layers)
  let P := r.atPoint (g.anchor j)
  let Q := r.atPoint (g.anchor l)
  let T := r.flip.atPoint (upper f g j)
  have hP : P.Fits g j (k*f.layers) := h.positive_fits r le_rfl (by omega)
  have hQ : Q.Fits g j (k*f.layers) := h.positive_fits r (by unfold l; omega) le_rfl
  have hT : T.Fits g j (k*f.layers) := h.negative_fits r j
  refine ⟨((P.low T).high Q).piece ((hP.low hT).high hQ),fun ω => ?_,fun ω => ?_,?_⟩
  · change max (min (P.site ω j) (T.site ω j)) (Q.site ω j) = P.site ω j
    rw [min_eq_left (h.first r j ω).2,max_eq_left (h.first r j ω).1]
  · change max (min (P.site ω l) (T.site ω l)) (Q.site ω l) = Q.site ω l
    exact max_eq_right ((min_le_right _ _).trans (h.last r j ω))
  · change ((P.low T).high Q).budget Λ j (k*f.layers) ≤ _
    apply ((P.low T).high_budget Q hΛ _ _).trans
    apply (add_le_add (P.low_budget T hΛ _ _) le_rfl).trans
    unfold P Q T
    rw [r.atPoint_budget _ hΛ,r.atPoint_budget _ hΛ,
      show (r.flip.atPoint (upper f g j)).budget Λ j (k*f.layers) = k*r.flip.mean Λ
        from r.flip.atPoint_budget _ hΛ _ _,r.mean_flip]
    exact le_of_eq (by ring)

end Narrow

end
end KPZ.Road
