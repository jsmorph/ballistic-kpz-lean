module

public import KPZ.Reference.Kernel
public import KPZ.Reference.Adjoint

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

def reverseRow (k : ℤ) (x : Row) : Row := fun i => -x (i-k)

def reverseField (k : ℤ) (z : Environment) : Environment :=
  fun t => move (-t-1-k) (z (-t-1))

def reverseState (k : ℤ) := Prod.map (reverseRow k) (reverseField k)

theorem iid_map {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : ℤ → X → X} (h : ∀ i, MeasurePreserving (f i) μ μ) :
    MeasurePreserving (fun x : ℤ → X => fun i => f i (x i)) (iid μ) (iid μ) := by
  refine ⟨Measurable.of_eval fun i => (h i).measurable.comp (measurable_pi_apply i),?_⟩
  have hm := Measure.infinitePi_map_pi (fun _ : ℤ => μ) (f := f) (fun i => (h i).measurable)
  simp only [fun i => (h i).map_eq] at hm
  exact hm

theorem reverse_field_law (k : ℤ) : MeasurePreserving (reverseField k) field field := by
  have ht : MeasurePreserving (fun z : Environment => fun t => z (-t-1)) field field :=
    ⟨by fun_prop,Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℤ => iid (expMeasure 1))
      (f := fun t : ℤ => -t-1) (by intro i j hij; dsimp at hij; omega)⟩
  exact (iid_map (iid (expMeasure 1)) (fun t => move_law _ (-t-1-k))).comp ht

theorem symmetric_step (n : ℕ) :
    MeasurePreserving (fun x : ℝ => -x) (stepLaw (rate 0 n)) (stepLaw (rate 0 n)) := by
  let a := rate 0 n
  have he : leftLaw a = rightLaw a := by
    unfold leftLaw rightLaw
    congr 1
    norm_num [a,rate,Set.mem_Ioo]
  have hs : (pairLaw a).map Prod.swap = pairLaw a := by
    rw [pairLaw,he,Measure.prod_swap]
  refine ⟨by fun_prop,?_⟩
  unfold stepLaw
  rw [Measure.map_map (by fun_prop) measurable_difference,
    show ((fun x : ℝ => -x) ∘ difference) = difference ∘ Prod.swap from
      funext fun x => neg_sub _ _,
    ← Measure.map_map measurable_difference measurable_swap,hs]

theorem reverse_state_law (n : ℕ) (k : ℤ) :
    MeasurePreserving (reverseState k) (process (rate 0 n)) (process (rate 0 n)) := by
  have ht := (iid_map _ (fun _ => symmetric_step n)).comp
    (move_law (stepLaw (rate 0 n)) (-k))
  exact ht.prod (reverse_field_law k)

theorem reverse_profile (k : ℤ) (x : Row) (i : ℤ) :
    profile (reverseRow k x) 0 i = profile x 0 (-k) - profile x 0 (i-k) := by
  let G : Row := fun j => profile x 0 (-k) - profile x 0 (j-k)
  have h₀ : G 0 = 0 := by simp [G]
  have hg : gradient G = reverseRow k x := by
    funext j
    have hh := congrFun (gradient_profile x 0) (j-k)
    simp only [G,gradient,reverseRow] at hh ⊢
    rw [show j-1-k = j-k-1 by ring]
    linarith
  change _ = G i
  rw [← hg,← h₀,profile_gradient]

theorem reverse_height (k : ℤ) (w : State) (m : ℕ) (i : ℤ) :
    descend m (profile (reverseRow k w.1) 0) (reverseField k w.2) i =
      profile w.1 0 (-k) - height m w (i+m-k) := by
  induction m generalizing i with
  | zero => simp [descend,reverse_profile,height,ascend]
  | succ m ih =>
    rw [descend,down,reverse,ih,ih]
    simp only [height,ascend,up,forward,reverseField,move,Nat.cast_succ]
    rw [show -(-↑m-1)-1 = (m:ℤ) by ring,
      show i+1+(↑m-k) = i+(↑m+1)-k by ring,
      show i+1+↑m-k = i+(↑m+1)-k by ring,
      show i+(↑m+1)-k-1 = i+↑m-k by ring]
    rw [min_sub_sub_left]
    ring

end
end KPZ.Reference
