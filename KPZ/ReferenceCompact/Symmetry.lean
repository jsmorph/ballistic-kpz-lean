module

public import KPZ.ReferenceCompact.Maps
public import KPZ.Geodesics.Laws.Translation
public import KPZ.Geodesics.Laws.Reflection
public import KPZ.Geodesics.Laws.Reversal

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
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}
open KPZDirectedLandscape
open scoped Intrinsic
open Intrinsic (Passage)
open KPZDirectedLandscape.FieldProbability
variable {Q : FieldLaw} {L : Set R4up} {δ ε : ℝ} {κ : ℕ → ℕ} {F : Passage}
variable {ι : Type*} {ℓ : Filter ι} {N : ι → ℕ} {Z : ι → Environment}
  {qx : R4up} {V : ι → Vertex} {t₀ t₁ t₂ : ℝ}
variable {γ : ProbabilityMeasure Draw}
open Geodesics

theorem whole_translate (n : ℕ) (a i : ℤ) (v : Vertex) (z : Environment) :
    whole n (Laws.translate i a v) z = whole n v (translate a i z) := by
  unfold whole value Laws.translate
  dsimp only
  rw [arc_shift]
  have he : entry (v.2.1+a) (v.1+i) z = entry v.2.1 v.1 (translate a i z) := by
    unfold entry translate moveField advance move
    congr 1 <;> ring
  rw [he]

theorem Joint.translation (h : Joint κ Q γ) (x t : ℝ) :
    MeasurePreserving (shiftField x t) (Q : Measure Passage) Q := by
  apply h.invariant (Laws.shift x t) (fun n => translate (coord n t) (site x n))
    (fun _ => translate_law _ _) (fun n => Laws.translate (site x n) (coord n t))
    _ (fun _ _ _ _ _ => whole_translate _ _ _ _ _)
  intro q
  have h₁ (a : ℝ) : Tendsto (fun n : ℕ =>
      ((site a n + site x n:ℤ):ℝ)/(n:ℝ)^2) atTop (𝓝 (a+x)) := by
    simp only [Int.cast_add,add_div]
    exact (site_limit _).add (site_limit _)
  have h₂ (s : ℝ) : Tendsto (fun n : ℕ =>
      ((coord n s + coord n t:ℤ):ℝ)/((n:ℝ)^3/2)) atTop (𝓝 (s+t)) := by
    simp only [Int.cast_add,add_div]
    exact (stamp _).add (stamp _)
  exact (h₁ _).prodMk_nhds ((h₂ _).prodMk_nhds ((h₁ _).prodMk_nhds (h₂ _)))

theorem whole_flip (n : ℕ) (h : Valid K X a₀ b₀ i j) (z : Environment) :
    whole n (-i,a₀,-j,b₀) z = whole n (i,a₀,j,b₀) (flipField z) := by
  simp only [whole,value,flip_arc h (flipField z),flip_flip]
  have he : entry a₀ (-i) z = entry a₀ i (flipField z) := by
    unfold entry flipField
    congr 1
    ring
  rw [he]

theorem Joint.reflection (h : Joint κ Q γ) :
    MeasurePreserving Laws.reflectField (Q : Measure Passage) Q := by
  apply h.invariant Laws.reflect (fun _ => flipField) (fun _ => flip_law)
    (fun _ => Laws.flip) _ (fun _ _ _ hi z => whole_flip _ hi.valid z)
  intro q
  have h₁ (a : ℝ) : Tendsto (fun n : ℕ =>
      ((-site a n:ℤ):ℝ)/(n:ℝ)^2) atTop (𝓝 (-a)) := by
    simp only [Int.cast_neg,neg_div]
    exact (site_limit _).neg
  exact (h₁ _).prodMk_nhds ((stamp _).prodMk_nhds ((h₁ _).prodMk_nhds (stamp _)))

theorem whole_rewind (n : ℕ) (h : Valid K X a₀ b₀ i j) (z : Environment) :
    whole n (j,-b₀,i,-a₀) z = whole n (i,a₀,j,b₀) (rotate (flipField z)) := by
  have he := whole_flip n (reversed h) z
  rw [neg_neg,neg_neg] at he
  rw [he]
  have hh := dual (reversed h) (flipField z)
  rw [neg_neg,neg_neg,neg_neg,neg_neg] at hh
  have ha : entry (-a₀) (-i) (flipField z) = entry a₀ i (rotate (flipField z)) := by
    unfold entry rotate
    congr 1 <;> ring
  simp only [whole,value,ha,hh]

theorem Joint.reversal (h : Joint κ Q γ) :
    MeasurePreserving Laws.reverseField (Q : Measure Passage) Q := by
  apply h.invariant Laws.invert (fun _ => rotate ∘ flipField)
    (fun _ => rotate_law.comp flip_law) (fun _ => Laws.rewind) _
    (fun _ _ _ hi z => whole_rewind _ hi.valid z)
  intro q
  have h₁ (s : ℝ) : Tendsto (fun n : ℕ =>
      ((-coord n s:ℤ):ℝ)/((n:ℝ)^3/2)) atTop (𝓝 (-s)) := by
    simp only [Int.cast_neg,neg_div]
    exact (stamp _).neg
  exact (site_limit _).prodMk_nhds ((h₁ _).prodMk_nhds ((site_limit _).prodMk_nhds (h₁ _)))

end
end KPZ.ReferenceCompact
