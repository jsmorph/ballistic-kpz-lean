module

public import KPZ.ReferenceCompact.Duality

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

def flipField (z : Environment) : Environment := fun t i => z t (t+1-i)

theorem flip_law : MeasurePreserving flipField field field := by
  apply iid_map (iid (expMeasure 1)) (f := fun t x i => x (t+1-i))
  intro t
  exact ⟨by fun_prop,Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℤ => expMeasure 1)
    (f := fun i : ℤ => t+1-i) (by intro i j hij;dsimp at hij;omega)⟩

theorem flip_flip (z : Environment) : flipField (flipField z) = z := by
  funext t i
  simp [flipField]

theorem reflected (h : Valid K X a₀ b₀ i j) : Valid K X a₀ b₀ (-i) (-j) := by
  obtain ⟨ha,_,_⟩ := h.feasible
  have he : |((-j - -i+(b₀-a₀):ℤ):ℝ)-span a₀ b₀/2| =
      |((j-i+(b₀-a₀):ℤ):ℝ)-span a₀ b₀/2| := by
    have hs : (span a₀ b₀:ℝ) = 2*((b₀:ℝ)-a₀) := by exact_mod_cast span_cast ha.le
    apply abs_eq_abs.mpr
    right
    push_cast
    linarith
  unfold Valid at *
  exact ⟨h.big,h.unit,h.long,h.short,he.trans_le h.close,he.trans_le h.bulk⟩

def across (a : ℤ) (f : Track) : Track := fun r => 2*a+r-f r

theorem reflected_le (h : Valid K X a₀ b₀ i j) (z : Environment) :
    arc a₀ b₀ i j z ≤ arc a₀ b₀ (-i) (-j) (flipField z) := by
  obtain ⟨ha,hi,hj⟩ := h.feasible
  obtain ⟨f,hf⟩ := optimal (advance (2*a₀) z) hi hj
  have hg : Route (across a₀ f) (-i+a₀) (-j+b₀) (span a₀ b₀) := by
    refine ⟨?_,?_,fun k hk => ?_⟩
    · unfold across
      rw [hf.initial]
      omega
    · unfold across
      rw [hf.terminal,span_cast ha.le]
      omega
    have := hf.step k hk
    unfold across
    omega
  rw [arc,arc,← hf.score]
  apply le_trans _ (hg.bound _)
  unfold price
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k _
  simp only [advance,flipField,across]
  congr 2
  omega

theorem flip_arc (h : Valid K X a₀ b₀ i j) (z : Environment) :
    arc a₀ b₀ i j z = arc a₀ b₀ (-i) (-j) (flipField z) := by
  apply le_antisymm (reflected_le h z)
  simpa only [neg_neg,flip_flip] using reflected_le (reflected h) (flipField z)

end
end KPZ.ReferenceCompact
