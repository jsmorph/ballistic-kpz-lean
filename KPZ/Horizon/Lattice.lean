module

public import KPZ.Reference.Evolution

@[expose] public section

namespace KPZ.Horizon

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference

variable {s t F G E : Row} {i : ℤ} {c : ℝ}

def peak (s : Row) (i : ℤ) : ℝ := ⨆ j : Set.Iic i, s j

def bounded (s : Row) (i : ℤ) : Prop := ∃ r : ℝ, ∀ j ≤ i, s j ≤ r

theorem bounded_iff : bounded s i ↔ BddAbove (Set.range fun j : Set.Iic i => s j) := by
  simp [bounded,bddAbove_def]

theorem peak_le_iff (h : bounded s i) {r : ℝ} :
    peak s i ≤ r ↔ ∀ j ≤ i, s j ≤ r := by
  let : Nonempty (Set.Iic i) := ⟨⟨i,Set.mem_Iic.mpr le_rfl⟩⟩
  simp [peak,ciSup_le_iff (bounded_iff.mp h)]

theorem peak_unbounded (h : ¬bounded s i) : peak s i = 0 :=
  Real.iSup_of_not_bddAbove (mt bounded_iff.mpr h)

theorem le_peak (h : bounded s i) {j : ℤ} (hj : j ≤ i) : s j ≤ peak s i :=
  (peak_le_iff h).mp le_rfl _ hj

private theorem split_bound (s : Row) (i : ℤ) (r : ℝ) :
    (∀ j ≤ i, s j ≤ r) ↔ (∀ j ≤ i-1, s j ≤ r) ∧ s i ≤ r := by
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega), h i le_rfl⟩
  rintro ⟨h,h'⟩ j hj
  rcases eq_or_ne j i with rfl|hne
  · exact h'
  exact h j (by omega)

private theorem split_peak
    (h : ∀ r, (∀ j ≤ i, t j ≤ r) ↔ (∀ j ≤ i-1, s j ≤ r) ∧ c ≤ r) :
    (bounded t i ↔ bounded s (i-1)) ∧
    (bounded s (i-1) → peak t i = max (peak s (i-1)) c) := by
  have he : bounded t i ↔ bounded s (i-1) := by
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨r,((h r).mp hr).1⟩
    rintro ⟨r,hr⟩
    exact ⟨max r c,(h _).mpr ⟨fun j hj => (hr j hj).trans (le_max_left _ _),le_max_right _ _⟩⟩
  refine ⟨he,fun hs => ?_⟩
  apply eq_of_forall_ge_iff
  intro r
  rw [peak_le_iff (he.mpr hs),h r,max_le_iff,peak_le_iff hs]

def score (F G : Row) : Row := fun i => G i - min (F (i-1)) (F i)

def joined (F G : Row) : Row := fun i => F i + peak (score F G) i

@[fun_prop] theorem measurable_joined {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → Row} (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun w => joined (X w) (Y w)) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp hx).add (Measurable.iSup fun j : Set.Iic i =>
    show Measurable (fun w => score (X w) (Y w) j) by unfold score; fun_prop)

private theorem split_score (F G E : Row) (i : ℤ) :
    let t := score (forward F E) (forward G (swapLayer (gradient F,E)).2)
    ∀ r, (∀ j ≤ i, t j ≤ r) ↔ (∀ j ≤ i-1, score F G j ≤ r) ∧ G i - F (i-1) ≤ r := by
  let E' := (swapLayer (gradient F,E)).2
  let F' := forward F E
  have he (j : ℤ) : score F' (forward G E') j = max (G (j-1)) (G j) - F (j-1) := by
    have h := congrFun (undo F E) (j-1)
    change min (F' (j-1)) (F' (j-1+1)) - E' (j-1+1) = _ at h
    rw [sub_add_cancel] at h
    change max (G (j-1)) (G j) + E' j - min (F' (j-1)) (F' j) = _
    linarith only [h]
  dsimp only
  intro r
  change (∀ j ≤ i, score F' (forward G E') j ≤ r) ↔ _
  simp only [he]
  unfold score
  constructor
  · intro h
    refine ⟨fun j hj => ?_,by have := h i le_rfl; grind⟩
    have h₀ := h j (by omega)
    have h₁ := h (j+1) (by omega)
    rw [add_sub_cancel_right] at h₁
    grind
  rintro ⟨h,h'⟩ j hj
  have h₀ := h (j-1) (by omega)
  rcases eq_or_ne j i with rfl|hne
  · grind
  have h₁ := h j (by omega)
  grind

theorem forward_joined (F G E : Row) :
    forward (joined F G) E =
      joined (forward F E) (forward G (swapLayer (gradient F,E)).2) := by
  funext i
  obtain ⟨he,hh⟩ := split_peak (split_score F G E i)
  obtain ⟨he',hh'⟩ := split_peak (split_bound (score F G) i)
  change max (F (i-1) + peak (score F G) (i-1)) (F i + peak (score F G) i) + E i =
    max (F (i-1)) (F i) + E i +
      peak (score (forward F E) (forward G (swapLayer (gradient F,E)).2)) i
  by_cases h : bounded (score F G) (i-1)
  · rw [hh h,hh' h]
    unfold score
    grind
  rw [peak_unbounded h,peak_unbounded (mt he.mp h),peak_unbounded (mt he'.mp h)]
  simp

private theorem peak_shift (h : ∀ j, t j = s j + c) (i : ℤ) :
    (bounded t i ↔ bounded s i) ∧
    (bounded s i → peak t i = peak s i + c) := by
  have he : bounded t i ↔ bounded s i := by
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨r-c,fun j hj => (le_sub_iff_add_le.mpr ((h j).symm.trans_le (hr j hj)))⟩
    rintro ⟨r,hr⟩
    exact ⟨r+c,fun j hj => (h j).trans_le (add_le_add_left (hr j hj) _)⟩
  refine ⟨he,fun hs => ?_⟩
  apply eq_of_forall_ge_iff
  intro r
  rw [peak_le_iff (he.mpr hs),← le_sub_iff_add_le,peak_le_iff hs]
  simp only [h,le_sub_iff_add_le]

theorem gradient_joined (F G : Row) :
    gradient (joined (profile (gradient F) 0) (profile (gradient G) 0)) =
      gradient (joined F G) := by
  have hs (F : Row) (j : ℤ) : profile (gradient F) 0 j = F j - F 0 := by
    have h := congrFun (profile_gradient F) j
    unfold profile at h ⊢
    linarith only [h]
  have he (j : ℤ) : score (profile (gradient F) 0) (profile (gradient G) 0) j =
      score F G j + (F 0 - G 0) := by
    simp only [score,hs,min_sub_sub_right]
    ring
  funext i
  simp only [gradient,joined,hs]
  obtain ⟨h₀,h₁⟩ := peak_shift he i
  obtain ⟨h₂,h₃⟩ := peak_shift he (i-1)
  have hb := (split_peak (split_bound (score F G) i)).1
  by_cases h : bounded (score F G) i
  · rw [h₁ h,h₃ (hb.mp h)]
    ring
  have h' := mt hb.mpr h
  rw [peak_unbounded (mt h₀.mp h),peak_unbounded (mt h₂.mp h'),
    peak_unbounded h,peak_unbounded h']
  ring

theorem move_joined (k : ℤ) (F G : Row) :
    joined (move k F) (move k G) = move k (joined F G) := by
  funext i
  let e : Set.Iic i ≃ Set.Iic (i+k) :=
    ⟨fun j => ⟨j.val+k,Set.mem_Iic.mpr (by have := Set.mem_Iic.mp j.prop; omega)⟩,
      fun j => ⟨j.val-k,Set.mem_Iic.mpr (by have := Set.mem_Iic.mp j.prop; omega)⟩,
      fun j => Subtype.ext (add_sub_cancel_right _ _),
      fun j => Subtype.ext (sub_add_cancel _ _)⟩
  change _ + _ = F (i+k) + peak (score F G) (i+k)
  congr 1
  unfold peak
  rw [← Equiv.iSup_comp e]
  congr 1
  funext j
  simp only [e,Equiv.coe_fn_mk,score,move]
  rw [show j.val-1+k = j.val+k-1 by ring]

end
end KPZ.Horizon
