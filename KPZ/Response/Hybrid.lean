module

public import KPZ.Response.SoftMaximum
public import KPZ.Response.SoftStep

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

structure PriceList where
  I : Finset ℤ
  nonempty : I.Nonempty
  site : ℤ → ℤ
  price : ℤ → ℝ

namespace PriceList

variable (L : PriceList)

def InWindow (R : ℕ) : Prop :=
  ∀ i ∈ L.I, L.site i ∈ window 0 R

def Gap (s t : ℤ) : Prop :=
  ∀ i ∈ L.I, L.site i ≤ s ∨ t ≤ L.site i

def left (τ : ℝ) (s : ℤ) (x : Heights) : ℝ :=
  ∑ i ∈ L.I with L.site i ≤ s, exp ((walk (L.site i) x + L.price i)/τ)

def right (τ : ℝ) (s t : ℤ) (x y : Heights) : ℝ :=
  ∑ i ∈ L.I with ¬ L.site i ≤ s,
    exp ((walk s x + (walk (L.site i) y - walk t y) + L.price i)/τ)

def step (τ : ℝ) (s t : ℤ) (x y : Heights) : ℝ → ℝ :=
  softStep τ (L.left τ s x) (L.right τ s t x y)

def reward (s t : ℤ) (y : Heights) (u : ℝ) (i : ℤ) :=
  if L.site i ≤ s then L.price i else walk (L.site i) y - walk t y + L.price i + u

def hybrid (τ : ℝ) (s : ℤ) (p : Heights × Heights) : ℝ :=
  softMax τ L.I fun i => walk (min (L.site i) s) p.1 +
    (walk (max (L.site i) s) p.2 - walk s p.2) + L.price i

theorem weights (τ : ℝ) (s t : ℤ) (x y : Heights) :
    Weights (L.left τ s x) (L.right τ s t x y) := by
  have ha : 0 ≤ L.left τ s x := Finset.sum_nonneg (fun _ _ => (exp_pos _).le)
  have hb : 0 ≤ L.right τ s t x y := Finset.sum_nonneg (fun _ _ => (exp_pos _).le)
  refine ⟨ha,hb,?_⟩
  obtain ⟨i,hi⟩ := L.nonempty
  by_cases he : L.site i ≤ s
  · exact add_pos_of_pos_of_nonneg
      (Finset.sum_pos (fun _ _ => exp_pos _) ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩) hb
  exact add_pos_of_nonneg_of_pos ha
    (Finset.sum_pos (fun _ _ => exp_pos _) ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩)

theorem step_eq (τ : ℝ) (s t : ℤ) (x y : Heights) (u : ℝ) :
    L.step τ s t x y u =
      smoothPrice τ L.I (fun i => min (L.site i) s) (L.reward s t y u) x := by
  unfold step softStep left right smoothPrice softMax
  rw [Finset.sum_mul,← Finset.sum_ite]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : L.site i ≤ s
  · simp [reward,he]
  simp only [reward,he,ite_false,min_eq_right (le_of_not_ge he),← Real.exp_add]
  congr 1
  ring

@[fun_prop] theorem measurable_left (τ : ℝ) (s : ℤ) : Measurable (L.left τ s) := by
  unfold left
  fun_prop

@[fun_prop] theorem measurable_right (τ : ℝ) (s t : ℤ) :
    Measurable (fun p : Heights × Heights => L.right τ s t p.1 p.2) := by
  unfold right
  fun_prop

theorem integrable_hybrid {P Q : Measure Heights} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : ∀ i, Integrable (walk i) P)
    (hQ : ∀ i, Integrable (walk i) Q) {τ : ℝ} (hτ : 0 < τ) (s : ℤ) :
    Integrable (L.hybrid τ s) (P.prod Q) := by
  let F := fun i (p : Heights × Heights) => walk (min (L.site i) s) p.1 +
    (walk (max (L.site i) s) p.2 - walk s p.2)
  exact integrable_softMax (F := F) (fun i => by unfold F; fun_prop)
    (fun i => ((hP _).comp_fst Q).add (((hQ _).comp_snd P).sub
      ((hQ _).comp_snd P))) hτ L.nonempty L.price

variable {L} {s t : ℤ} {R : ℕ}

theorem InWindow.min (h : L.InWindow R) (hs : s ∈ window 0 R) :
    ∀ i ∈ L.I, min (L.site i) s ∈ window 0 R ∧ min (L.site i) s ≤ s := by
  intro i hi
  refine ⟨?_,min_le_right _ _⟩
  rcases min_choice (L.site i) s with he|he
  · exact he.symm ▸ h i hi
  · rwa [he]

theorem pre (L : PriceList) (s t : ℤ) (τ : ℝ) (x y : Heights) :
    L.step τ s t x y (walk t y - walk s y) = L.hybrid τ s (x,y) := by
  rw [step_eq]
  apply softMax_congr
  intro i hi
  simp only [reward]
  split
  next he => rw [max_eq_right he]; ring
  next he => rw [max_eq_left (le_of_not_ge he)]; ring

theorem Gap.post (h : L.Gap s t) (hst : s ≤ t) (τ : ℝ) (x y : Heights) :
    L.step τ s t x y (walk t x - walk s x) = L.hybrid τ t (x,y) := by
  rw [step_eq]
  apply softMax_congr
  intro i hi
  simp only [reward]
  split
  next he =>
    rw [min_eq_left he,min_eq_left (he.trans hst),max_eq_right (he.trans hst)]
    ring
  next he =>
    have he' := (h i hi).resolve_left he
    rw [min_eq_right (le_of_not_ge he),min_eq_right he',max_eq_left he']
    ring

end PriceList

end Response

end
end KPZ
