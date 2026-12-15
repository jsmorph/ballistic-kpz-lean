module

public import KPZ.ReferenceCompact.Arc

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

def rotate (z : Environment) : Environment := fun t i => z (-t-2) (-i)

theorem rotate_law : MeasurePreserving rotate field field := by
  have he : rotate = advance 1 ∘ backEnv 0 := by
    funext z t i
    simp only [Function.comp_apply,advance,backEnv,rotate,Nat.cast_zero]
    rw [show (0:ℤ)-1-(1+t) = -t-2 by ring]
  rw [he]
  exact (advance_law _).comp (backEnv_law _)

theorem rotate_rotate (z : Environment) : rotate (rotate z) = z := by
  funext t i
  simp [rotate]

theorem reversed (h : Valid K X a₀ b₀ i j) : Valid K X (-b₀) (-a₀) (-j) (-i) := by
  unfold Valid span
  rw [show -a₀ - -b₀ = b₀-a₀ by ring,show -i - -j = j-i by ring]
  exact h

theorem full_price (z : Environment) {f : Track} (hf : Route f (i+a₀) j m) :
    price (advance (2*a₀) z) f m + entry a₀ i z =
      (∑ k ∈ Finset.range (m+1), z (2*a₀+k-1) (f k)) - 2*m := by
  rw [Finset.sum_range_succ']
  simp only [price,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,show ∀ k : ℤ, 2*a₀+(k+1)-1 = 2*a₀+k from fun _ => by ring,
    Nat.cast_zero,hf.initial,add_zero,entry,advance]
  ring

def backwards (f : Track) (m : ℕ) : Track := fun k => -f (m-k)

theorem backwards_route {f : Track} (h : Route f i j m) :
    Route (backwards f m) (-j) (-i) m := by
  refine ⟨by simp [backwards,h.terminal],by simp [backwards,h.initial],?_⟩
  intro k hk
  have he := h.step (m-(k+1)) (by omega)
  rw [show m-(k+1)+1 = m-k by omega] at he
  unfold backwards
  omega

theorem dual_le (h : Valid K X a₀ b₀ i j) (z : Environment) :
    arc a₀ b₀ i j z + entry a₀ i z ≤
      arc (-b₀) (-a₀) (-j) (-i) (rotate z) + entry (-b₀) (-j) (rotate z) := by
  obtain ⟨ha,hi,hj⟩ := h.feasible
  obtain ⟨f,hf⟩ := optimal (advance (2*a₀) z) hi hj
  let m := span a₀ b₀
  have hm : (m:ℤ) = 2*(b₀-a₀) := span_cast ha.le
  have hg : Route (backwards f m) (-j + -b₀) (-i + -a₀) m := by
    rw [← neg_add,← neg_add]
    exact backwards_route hf.toRoute
  have hs : span (-b₀) (-a₀) = m := by unfold m span; rw [show -a₀ - -b₀ = b₀-a₀ by ring]
  rw [arc,arc,hs,← hf.score]
  apply le_trans _ (add_le_add_left (hg.bound (advance (2*(-b₀)) (rotate z))) _)
  rw [full_price z hf.toRoute,full_price (rotate z) hg]
  apply le_of_eq
  congr 1
  rw [← Finset.sum_range_reflect (fun k : ℕ => z (2*a₀+(k:ℤ)-1) (f k))]
  apply Finset.sum_congr rfl
  intro k hk
  have hl := Finset.mem_range.mp hk
  simp only [Nat.add_sub_cancel,backwards,rotate,neg_neg]
  congr 1
  omega

theorem dual (h : Valid K X a₀ b₀ i j) (z : Environment) :
    arc a₀ b₀ i j z + entry a₀ i z =
      arc (-b₀) (-a₀) (-j) (-i) (rotate z) + entry b₀ j z := by
  have hu := dual_le h z
  have hl := dual_le (reversed h) (rotate z)
  rw [neg_neg,neg_neg,neg_neg,neg_neg,rotate_rotate] at hl
  have he : entry (-b₀) (-j) (rotate z) = entry b₀ j z := by
    simp only [entry,rotate]
    congr 1 <;> ring
  rw [he] at hl hu
  exact le_antisymm hu hl

end
end KPZ.ReferenceCompact
