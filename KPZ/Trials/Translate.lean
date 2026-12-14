module

public import KPZ.Trials.Increasing

@[expose] public section

namespace KPZ.Trials

open MeasureTheory Filter Set Penalty Road Local Junction Tests Activation
open scoped Classical
noncomputable section

variable {c : Setup} {J P T D R r t k m : ℕ} {ω : Inputs} {x y z : Point} {a b u v : ℝ}

variable {F : Filter ℕ} {C : ℕ → Setup} {p : ℝ}
variable {w : Fin k → Point} {H : ℕ}
variable {j : ℤ} {ε s s' : ℝ}

def moved (x : Point) (S : Set Point) := {p | p-x ∈ S}

theorem moved_finite (x : Point) {S : Set Point} (hs : S.Finite) : (moved x S).Finite :=
  hs.preimage (show Function.Injective (fun p : Point => p-x) from fun _ _ h => sub_left_inj.mp h).injOn

theorem moved_uses {α : Type*} {S : Set Point} {f : Inputs → α} (x : Point) (h : Uses S f) :
    Uses (moved x S) (f ∘ shift x) := by
  intro ω η he
  apply h
  intro p hp
  exact (agree_shift _ _ _ _).mpr (he _ (by simpa [moved] using hp))

theorem moved_increasing {S : Set Point} {f : Inputs → ℝ} (x : Point) (h : Increasing S f) :
    Increasing (moved x S) (f ∘ shift x) := by
  intro i hi ω η he hb
  apply h (i-x) hi
  · intro p hp
    exact (agree_shift _ _ _ _).mpr (he _ (fun hx => hp (eq_sub_iff_add_eq.mpr hx)))
  have hx (ω : Inputs) : bit (i-x) (shift x ω) = bit i ω :=
    show bit (i-x+x) ω = bit i ω by rw [sub_add_cancel]
  rwa [hx,hx]

theorem resample_shift (x : Point) (S : Set Point) (ω η : Inputs) :
    shift x (resample (moved x S) ω η) = resample S (shift x ω) (shift x η) := by
  refine Prod.ext ?_ ?_
  · funext l j
    change bit ((l,j)+x) (resample (moved x S) ω η) = _
    have he : (l,j)+x ∈ moved x S ↔ (l,j) ∈ S := by simp [moved]
    simp only [bit,resample,fill_eq,mem_compl_iff,Prod.mk.eta,he]
    rfl
  · funext p
    simp [shift,resample,fill_eq,moved]

theorem avg_shift (Λ : ℕ) (x : Point) (S : Set Point) {f : Inputs → ℝ} (hf : Measurable f) :
    avg Λ (moved x S) (f ∘ shift x) = avg Λ S f ∘ shift x := by
  funext ω
  simp only [Function.comp_apply,avg_def,resample_shift]
  exact integral_preserving (shift_law Λ x) (hf.comp (measurable_resample S (shift x ω)))

theorem moved_box (c : Setup) (x : Point) (D : ℕ) :
    moved (c.base x) (box c.f (c.base 0) D) = box c.f (c.base x) D := by
  ext p
  simp [moved,box]

def trial (c : Setup) (P t R r : ℕ) (j : ℤ) (u : ℝ) (x : Point) :=
  ind (cheap c P (R*t) (finish t j) (-u*r)) ∘ shift (c.base x)

def varied (c : Setup) (t R : ℕ) (x : Point) :=
  moved (c.base x) (middle c t (R*t))

theorem varied_finite (c : Setup) (t R : ℕ) (x : Point) : (varied c t R x).Finite :=
  moved_finite _ (finite_middle _ _ _)

theorem trial_unit (c : Setup) (P t R r : ℕ) (j : ℤ) (u : ℝ) (x : Point) :
    UnitTest (trial c P t R r j u x) :=
  (unit_ind (measurableSet_setOfPred.mpr (Realize.measurable_travel _ _ _ _ _ _))).comp
    (shift_law c.Λ _).measurable

theorem trial_increasing (c : Setup) (ht : 4*nodeRadius P < t) (R r : ℕ) (j : ℤ) (u : ℝ)
    (x : Point) : Increasing (varied c t R x) (trial c P t R r j u x) :=
  moved_increasing _ (cheap_increasing _ ht _ _ _)

theorem trial_uses (c : Setup) (P r : ℕ) (hj : |j| ≤ (R:ℤ)*t) (u : ℝ) (x : Point) :
    Uses (box c.f (c.base x) (R*t+t+nodeRadius P)) (trial c P t R r j u x) := by
  rw [← moved_box]
  exact moved_uses _ ((cheap_event c P hj _).uses_ind.mono inter_subset_right)

theorem trial_travel (h : trial c P t R r j u x ω ≠ 0) :
    Travel c P ω x (finish t j+x) (-u*r) (c.square x (R*t)) := by
  have hc : shift (c.base x) ω ∈ cheap c P (R*t) (finish t j) (-u*r) := by
    by_contra hn
    exact h (Set.indicator_of_notMem hn (fun _ => (1:ℝ)))
  exact Travel.move hc

def unlikely (c : Setup) (P t R r : ℕ) (j : ℤ) (u : ℝ) (x : Point) :=
  {ω | avg c.Λ (varied c t R x) (trial c P t R r j u x) ω < threshold r}

theorem unlikely_event (c : Setup) (P r : ℕ) (hj : |j| ≤ (R:ℤ)*t) (u : ℝ) (x : Point) :
    Event (box c.f (c.base x) (R*t+t+nodeRadius P)) (unlikely c P t R r j u x) :=
  ⟨measurableSet_lt (((trial_unit _ _ _ _ _ _ _ _).avg _ _).meas) measurable_const,
    (avg_uses (trial_uses c P r hj u x) c.Λ (varied c t R x)).comp (fun q => q < threshold r)⟩

theorem unlikely_prob (c : Setup) (P t R r : ℕ) (j : ℤ) (u : ℝ) (x : Point) :
    (inputs c.Λ).real (unlikely c P t R r j u x) = (inputs c.Λ).real (failure c P t R r j u) := by
  have hm : MeasurableSet (cheap c P (R*t) (finish t j) (-u*r)) :=
    measurableSet_setOfPred.mpr (Realize.measurable_travel _ _ _ _ _ _)
  have he : unlikely c P t R r j u x = shift (c.base x) ⁻¹' failure c P t R r j u := by
    rw [unlikely,trial,varied,avg_shift _ _ _ (unit_ind hm).meas]
    rfl
  rw [he]
  exact (shift_law _ _).measureReal_preimage (low_exterior hm _ _ _).meas.nullMeasurableSet

end
end KPZ.Trials
