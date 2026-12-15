module

public import KPZ.Reference.ReverseLaw

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Response (walk)

abbrev Points := ℚ → ℝ
abbrev Observations := Points × Points

def read (h : ℝ) (n : ℕ) (w : Rows) : Observations :=
  (fun q => w.1 (site q n) / (2*n),fun q => w.2 (half h n + site q n) / (2*n))

def observe (h : ℝ) (n : ℕ) := read h n ∘ along (2*half h n) ∘ anchored

def turn (v : Observations) : Observations :=
  (fun q => v.2 0 - v.2 q,fun q => v.2 0 - v.1 q)

def recenter (v : Points) : Points := fun q => v q - v 0

@[fun_prop] theorem measurable_read (h : ℝ) (n : ℕ) : Measurable (read h n) := by
  unfold read
  fun_prop

@[fun_prop] theorem measurable_observe (h : ℝ) (n : ℕ) : Measurable (observe h n) := by
  unfold observe
  fun_prop

@[fun_prop] theorem continuous_turn : Continuous turn := by unfold turn; fun_prop

@[fun_prop] theorem continuous_recenter : Continuous recenter := by unfold recenter; fun_prop

theorem observe_fst (h : ℝ) (n : ℕ) (w : State) (q : ℚ) :
    (observe h n w).1 q = walk (site q n) w.1 / (2*n) := by
  simp [observe,read,along,initial,anchored,profile]

theorem observe_snd (h : ℝ) (n : ℕ) (w : State) (q : ℚ) :
    (observe h n w).2 q = scaledOutput h q n w := rfl

@[simp] theorem site_zero (n : ℕ) : site 0 n = 0 := by simp [site]

theorem turn_exact (h : ℝ) (n : ℕ) (w : State) :
    read h n (pin (against (2*half h n) (anchored (reverseState (half h n) w)))) =
      turn (observe h n w) := by
  ext q
  · simp only [read,pin,against,anchored,initial,noise,reverseState,Prod.map_fst,Prod.map_snd,
      reverse_height,turn,observe_snd,scaledOutput,Rat.cast_zero,site_zero,Nat.cast_mul,
      Nat.cast_ofNat]
    rw [show site q n + 2*(half h n:ℤ)-half h n = half h n + site q n by ring,
      show (0:ℤ) + 2*half h n - half h n = half h n by ring, add_zero]
    ring
  · simp only [read,pin,against,anchored,initial,noise,reverseState,Prod.map_fst,Prod.map_snd,
      reverse_height,reverse_profile,turn,observe_snd,observe_fst,scaledOutput,Rat.cast_zero,
      site_zero,Nat.cast_mul,Nat.cast_ofNat]
    rw [show (0:ℤ) + 2*half h n - half h n = half h n by ring,add_zero,
      show (half h n:ℤ) + site q n - half h n = site q n by ring]
    simp only [profile]
    ring

theorem pinned_law (h : ℝ) (n : ℕ) :
    IdentDistrib (observe h n) (turn ∘ observe h n)
      (process (rate 0 n)) (process (rate 0 n)) := by
  let k := half h n
  have hi := (pin_law (rate 0 n) (2*k)).comp (measurable_read h n)
  have ht := reverse_state_law n k
  have hm := (measurable_read h n).comp
    (measurable_pin.comp ((measurable_against (2*k)).comp measurable_anchored))
  have he : turn ∘ observe h n =
      (read h n ∘ pin ∘ against (2*k) ∘ anchored) ∘ reverseState k :=
    funext fun w => (turn_exact h n w).symm
  rw [he]
  refine ⟨hi.aemeasurable_fst,(hm.comp ht.measurable).aemeasurable,?_⟩
  rw [← Measure.map_map hm ht.measurable,ht.map_eq]
  exact hi.map_eq

theorem moved_walk (F : Row) (k i : ℤ) :
    walk i (move k (gradient F)) = F (k+i) - F k := by
  have he : move k (gradient F) = gradient (move k F) := by
    ext j
    simp only [move,gradient]
    rw [show j+k-1 = j-1+k by ring]
  rw [he]
  have hp := congrFun (profile_gradient (move k F)) i
  change walk i (gradient (move k F)) + _ = _ at hp
  rw [eq_sub_of_add_eq hp]
  simp only [move,zero_add,add_comm i k]

theorem increments_law (a : Rate) (h : ℝ) (n : ℕ) :
    IdentDistrib (fun w => recenter (observe h n w).2) (fun w => (observe h n w).1)
      (process a) (process a) := by
  let g (x : Row) : Points := fun q => walk (site q n) x / (2*n)
  have hg : Measurable g := Measurable.of_eval fun q => (Response.measurable_walk _).div_const _
  have ht := (move_law _ (half h n)).comp (height_gradients a (2*half h n))
  have he : (fun w => recenter (observe h n w).2) =
      g ∘ (move (half h n) ∘ gradient ∘ height (2*half h n)) := by
    ext w q
    simp only [recenter,observe_snd,scaledOutput,Function.comp_apply,g,moved_walk,
      Rat.cast_zero,site_zero,add_zero,sub_div]
  have hf : (fun w => (observe h n w).1) = g ∘ Prod.fst :=
    funext fun w => funext fun q => observe_fst h n w q
  have hp : MeasurePreserving Prod.fst (process a) (iid (stepLaw a)) := measurePreserving_fst
  rw [he,hf]
  refine ⟨(hg.comp ht.measurable).aemeasurable,(hg.comp hp.measurable).aemeasurable,?_⟩
  rw [← Measure.map_map hg ht.measurable,ht.map_eq,← Measure.map_map hg hp.measurable,hp.map_eq]

end
end KPZ.Reference
