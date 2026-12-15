module

public import KPZ.ReferenceCompact.Stationary

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}

theorem push {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} {f : Ω → Λ} {P : Λ → Prop} (h : MeasurePreserving f μ ν)
    (hp : MeasurableSet {z | P z}) (he : Except μ C (fun w => P (f w))) : Except ν C P := by
  change ν.real {z | P z}ᶜ ≤ C
  rw [← h.measureReal_preimage hp.compl.nullMeasurableSet]
  exact he

def Starts (m : ℕ) (j : ℤ) (S : Set ℤ) (w : State) : Prop :=
  ∃ i ∈ Icc (j-m) j, i ∈ S ∧ Reference.height m w j = walk i w.1 + Reference.point w.2 i m j

def UpperOn (m r : ℕ) (j k : ℤ) (T : Set ℤ) (R : ℝ) (z : Environment) : Prop :=
  ∀ l ∈ T, l ∈ Icc 0 (m:ℤ) → l ∈ Icc (k+j-r) (k+j) →
    Reference.point z 0 m l + Reference.point (delay m z) l r (k+j) ≤ Reference.point z 0 m j + R

theorem measurable_upper (m r : ℕ) (j k : ℤ) (T : Set ℤ) (R : ℝ) :
    MeasurableSet {z | UpperOn m r j k T R z} := by
  unfold UpperOn
  simp only [ofPred_forall]
  repeat' (apply MeasurableSet.iInter; intro)
  have h : Measurable (delay m) := by unfold delay;fun_prop
  exact measurableSet_le ((continuous_point _ _ _).measurable.add
      ((continuous_point _ _ _).measurable.comp h))
    ((continuous_point _ _ _).measurable.add measurable_const)

theorem upper_on {S T : Set ℤ} (hm : j ∈ Icc 0 (m:ℤ))
    (ho : ∀ i ∈ S, ∀ l ∈ T, (0 ≤ i ∧ j ≤ l) ∨ (i ≤ 0 ∧ l ≤ j))
    (hs : Except (process β) A (Starts m j S))
    (hu : Except (process β) B (fun w => Reference.height r w k ≤ R)) :
    Except field (A+B) (UpperOn m r j k T R) := by
  have he := hs.and (hu.pull (slice_law β m j))
  apply push (measurePreserving_snd (μ := iid (stepLaw β)) (ν := field))
    (measurable_upper m r j k T R)
  apply he.imp
  rintro w ⟨⟨i,hi,hS,hw⟩,hv⟩ l hl h₁ h₂
  exact stationary_segment hm h₁ hi (ho i hS l hl) hw h₂ hv

theorem upper_point (hj : j ∈ Icc 0 (m:ℤ)) (hk : k+j ∈ Icc 0 ((m+r:ℕ):ℤ))
    (h₁ : Except (process α) A (Starts m j (Ici 0)))
    (h₂ : Except (process β) A (Starts m j (Iic 0)))
    (h₃ : Except (process α) B (fun w => Reference.height r w k ≤ R))
    (h₄ : Except (process β) B (fun w => Reference.height r w k ≤ R)) :
    Except field (A+B+(A+B)) (fun z =>
      Reference.point z 0 (m+r) (k+j) - Reference.point z 0 m j ≤ R) := by
  have hr : Except field (A+B) (UpperOn m r j k (Ici j) R) :=
    upper_on hj (fun _ hi _ hl => Or.inl ⟨hi,hl⟩) h₁ h₃
  have hl : Except field (A+B) (UpperOn m r j k (Iic j) R) :=
    upper_on hj (fun _ hi _ hl => Or.inr ⟨hi,hl⟩) h₂ h₄
  apply (hr.and hl).imp
  rintro z ⟨hp,hq⟩
  obtain ⟨f,hf⟩ := optimal z hk.1 (show k+j ≤ 0+((m+r:ℕ):ℤ) by simpa using hk.2)
  obtain ⟨hs,ht⟩ := hf.split
  have hm : f m ∈ Icc 0 (m:ℤ) := by simpa [mem_Icc] using hs.toRoute.ends
  have hn : f m ∈ Icc (k+j-r) (k+j) := by
    have := ht.toRoute.ends
    rw [mem_Icc]
    omega
  rw [← hf.score,price_split,hs.score,ht.score,sub_le_iff_le_add,add_comm R]
  rcases le_total j (f m) with h|h
  · exact hp _ h hm hn
  exact hq _ h hm hn

end
end KPZ.ReferenceCompact
