module

public import KPZ.ReferenceSpatial.Stopping

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
variable {f g : Track}

def turn (m : ℕ) (z : Environment) : Environment := moveField m (backEnv (2*m) z)

theorem turn_law (m : ℕ) : MeasurePreserving (turn m) field field :=
  (moveField_law _).comp (backEnv_law _)

/-- Reversing arrival weights repeats the last vertex as the first step. -/
def mirror (m : ℕ) (f : Track) : Track := fun r => -(m:ℤ)-f (2*m-(r-1))

theorem mirror_route (hf : Route f (-m) 0 (2*m)) (ht : t ≤ 2*m) :
    Route (mirror m f) (-m) (mirror m f t) t := by
  refine ⟨?_,rfl,fun k hk => ?_⟩
  · simp [mirror,hf.terminal]
  by_cases he : k = 0
  · subst k
    exact Or.inl rfl
  have hs := hf.step (2*m-k) (by omega)
  unfold mirror
  rw [show 2*m-(k-1) = 2*m-k+1 by omega,Nat.add_sub_cancel]
  omega

theorem price_reflect (z : Environment) (f : Track) (ht : t ≤ 2*m) :
    price z f (2*m) = price z f t + price (turn m z) (mirror m f) (2*m-t) := by
  have he := Finset.sum_range_add (fun k : ℕ => z k (f (k+1))-2) t (2*m-t)
  rw [Nat.add_sub_of_le ht] at he
  unfold price
  rw [he,← Finset.sum_range_reflect (fun k : ℕ => z (t+k:ℕ) (f (t+k+1))-2)]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  unfold turn moveField move backEnv mirror
  rw [Nat.add_sub_cancel,show t+(2*m-t-1-k)+1 = 2*m-k by omega,
    show ((t+(2*m-t-1-k):ℕ):ℤ) = ((2*m:ℕ):ℤ)-1-k by omega]
  ring_nf

end
end KPZ.ReferenceSpatial
