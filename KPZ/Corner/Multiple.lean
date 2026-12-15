module

public import KPZ.Corner.Multiple.Basic
public import KPZ.Corner.Weights
public import KPZ.Corner.Completion

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Reference ReferenceSpatial
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι] {p : ι → Cell} {x : Cell}
    {z z' : Environment} {u : ℕ → ℤ} {N : ℕ} {D : Shape}

private def incoming (T : Cell → Environment → ℝ) (x : Cell) (z : Environment) :=
  max (T (x.1-1,x.2) z) (if x.2 = 0 then 0 else T (x.1,x.2-1) z)

private theorem incoming_mono {T T' : Cell → Environment → ℝ}
    (h : ∀ y : Cell, y < x → T y z ≤ T' y z') : incoming T x z ≤ incoming T' x z' := by
  refine max_le_max (h _ ⟨⟨by dsimp; omega,le_rfl⟩,
    fun h => by have := h.1; dsimp at this; omega⟩) ?_
  split
  · exact le_rfl
  next => exact h _ ⟨⟨le_rfl,Nat.sub_le _ _⟩,fun h => by have := h.2; dsimp at this; omega⟩

private theorem incoming_le {T : Cell → Environment → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ y : Cell, y < x → T y z ≤ t) : incoming T x z ≤ t := by
  refine (incoming_mono (T' := fun _ _ => t) (z' := z) h).trans ?_
  exact max_le le_rfl (by split; exact ht; exact le_rfl)

private theorem single_step {q : Cell} (hz : ∀ i j, 0 < z i j) (h : q ≤ x) :
    between q x z = incoming (between q) x z + z (site x).1 (site x).2 := by
  rw [between_eq_arrival h.2, recurrence (z := shiftEnv q z) (x := (x.1-q.1,x.2-q.2))
    (fun i j => (hz _ _).le) (sub_nonneg.mpr h.1)]
  have hv := h.2
  unfold incoming previous
  rw [between_eq_arrival (x := (x.1-1,x.2)) h.2]
  dsimp only [site,shiftEnv]
  congr 2
  · rw [sub_right_comm x.1 q.1]
  · by_cases he : q.2 = x.2
    · rw [ite_eq_left (by omega)]
      split
      · rfl
      next hx =>
        rw [between,ite_eq_right (by intro he; have := he.2; dsimp at this; omega)]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),
      between_eq_arrival (x := (x.1,x.2-1)) (by dsimp; omega)]
    rw [show x.2-q.2-1=x.2-1-q.2 by omega]
  · omega
  · omega

private theorem incoming_nonneg (hz : ∀ i j, 0 < z i j) (p : ι → Cell) (x : Cell) :
    0 ≤ incoming (arrivals p) x z := le_max_of_le_left (arrivals_nonneg hz _ _)

private theorem step (hz : ∀ i j, 0 < z i j) (hx : covered p x) :
    arrivals p x z = incoming (arrivals p) x z + z (site x).1 (site x).2 := by
  refine le_antisymm (arrivals_le.mpr fun i => ?_) (le_sub_iff_add_le.mp ?_)
  · by_cases hi : p i ≤ x
    · rw [single_step hz hi]
      exact add_le_add_left (incoming_mono fun y _ => between_le_arrivals p y z i) _
    rw [between,ite_eq_right hi]
    exact add_nonneg (incoming_nonneg hz _ _) (hz _ _).le
  have hw : 0 ≤ arrivals p x z - z (site x).1 (site x).2 := by
    obtain ⟨i,hi⟩ := hx
    have hn : 0 ≤ between (p i) (x.1-1,x.2) z := by
      by_cases he : p i ≤ (x.1-1,x.2)
      · rw [between_eq_arrival he.2]
        exact (arrival_pos (fun _ _ => hz _ _) (sub_nonneg.mpr he.1)).le
      simp [between,he]
    apply sub_nonneg.mpr
    refine le_trans ?_ (between_le_arrivals p x z i)
    rw [single_step hz hi]
    exact le_add_of_nonneg_left (le_max_of_le_left hn)
  have hi (i : ι) : incoming (between (p i)) x z ≤ arrivals p x z - z (site x).1 (site x).2 := by
    by_cases hv : p i ≤ x
    · rw [le_sub_iff_add_le,← single_step hz hv]
      exact between_le_arrivals p x z i
    apply incoming_le hw
    intro y hy
    rw [between,ite_eq_right (fun h => hv (h.trans hy.le))]
    exact hw
  unfold incoming at hi ⊢
  refine max_le (arrivals_le.mpr fun i => (le_max_left _ _).trans (hi i)) ?_
  split
  · exact hw
  next ht =>
    simp only [ite_eq_right ht] at hi
    exact arrivals_le.mpr fun i => (le_max_right _ _).trans (hi i)

private theorem incoming_congr {T : Cell → Environment → ℝ}
    (h : ∀ y : Cell, y < x → T y z = T y z') : incoming T x z = incoming T x z' :=
  le_antisymm (incoming_mono fun y hy => (h y hy).le)
    (incoming_mono fun y hy => (h y hy).ge)

private theorem single_congr (hz : ∀ i j, 0 < z i j) (hz' : ∀ i j, 0 < z' i j)
    (he : ∀ r : Site, r ≠ site x → z r.1 r.2 = z' r.1 r.2)
    {y : Cell} (hxy : ¬x ≤ y) (q : Cell) : between q y z = between q y z' := by
  by_cases hy : q ≤ y
  · rw [single_step hz hy, single_step hz' hy]
    refine congrArg₂ (· + ·) (incoming_congr ?_) (he (site y) fun h => hxy (site_inj h).ge)
    intro w hw
    exact single_congr hz hz' he (fun h => hxy (h.trans hw.le)) q
  simp [between,hy]
termination_by (y.1-q.1+1).toNat + y.2
decreasing_by
  have h₀ := hy.1
  have h₁ := hw.le.1
  have h₂ := hw.le.2
  have hn : w.1 ≠ y.1 ∨ w.2 ≠ y.2 := by
    by_contra! he
    exact hw.ne (Prod.ext he.1 he.2)
  omega

private theorem measurable_incoming (p : ι → Cell) (x : Cell) :
    Measurable (incoming (arrivals p) x) := by
  unfold incoming
  by_cases hv : x.2 = 0 <;> simp only [hv,↓reduceIte] <;> fun_prop

private theorem independent (p : ι → Cell) (hx : x ∈ corners D) :
    IndepFun (fun z : Environment => z (site x).1 (site x).2)
      (fun z => (incoming (arrivals p) x z,finish (arrivals p) (D.erase x) z)) field := by
  apply weight_independent _ ((measurable_incoming p x).prodMk
    (measurable_finish (fun y => (continuous_arrivals p y).measurable) _))
  intro z z' hz hz' he
  have ht (y : Cell) (hy : ¬x ≤ y) : arrivals p y z = arrivals p y z' := by
    simp only [arrivals,single_congr hz hz' he hy]
  refine Prod.ext (incoming_congr fun y hy => ht y hy.not_ge) ?_
  have hd (y : Cell) (hy : y ∈ D.erase x) : arrivals p y z = arrivals p y z' := by
    obtain ⟨hn,hy⟩ := Finset.mem_erase.mp hy
    exact ht y (fun h => hn ((mem_corners.mp hx).2 y hy h))
  simp only [finish,Finset.image_congr hd]

theorem arrivals_solves (h : ∀ x : Cell, x.2 < N → (u x.2 ≤ x.1 ↔ covered p x)) :
    Solves u N (completion field (arrivals p)) := by
  have hc {D : Shape} (hD : Fits u N D) (x : Cell) (hx : x ∈ D) : covered p x :=
    (h x (hD.1 x hx).1).mp (hD.1 x hx).2
  apply completion_solves fun x => (continuous_arrivals p x).measurable
  · intro D hD
    filter_upwards [positive] with z hz
    exact ⟨fun x hx => arrivals_pos hz (hc hD x hx),
      fun x hx _ _ hxy => arrivals_lt hz (hc hD x hx) hxy⟩
  intro D hD x hx
  have hw := weight_law (site x)
  refine ⟨incoming (arrivals p) x,_,measurable_incoming p x,⟨hw.measurable.aemeasurable,hw.map_eq⟩,
    independent p hx,?_⟩
  filter_upwards [positive] with z hz
  have ha := (mem_corners.mp hx).1
  refine ⟨incoming_nonneg hz p x,incoming_le (finish_nonneg _ _ _) ?_,step hz (hc hD x ha)⟩
  intro y hy
  by_cases hv : covered p y
  · have he := (h y (hy.le.2.trans_lt (hD.1 x ha).1)).mpr hv
    exact le_finish _ _ (Finset.mem_erase.mpr ⟨hy.ne,hD.2 x ha y hy.le he⟩)
  rw [arrivals_uncovered hv]
  exact finish_nonneg _ _ _

end

end KPZ.Corner
