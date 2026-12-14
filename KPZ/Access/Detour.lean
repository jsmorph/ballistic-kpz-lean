module

public import KPZ.Access.Replace
public import KPZ.Activation.Block

@[expose] public section

namespace KPZ.Access

open MeasureTheory Set Penalty Road Local Junction Filter
open scoped Classical
noncomputable section

variable {c : Setup} {J P B L N : ℕ} {ω : Inputs} {z x y : Point} {H p : ℝ}

open Activation Trials Tests

variable {t R r : ℕ} {j : ℤ} {l a b d : Marked} {ξ : Inputs}
  {u q : ℝ} {w : List Vertex} {X : ℤ → ℤ}

variable {i m n T : ℕ} {k e : ℤ}
variable {F : ℕ → ℝ} {A : ℝ}

variable {S V : Set Point} {η : Inputs} {D : Inputs → ℝ}

def Outside (S : Set Point) (l : Marked) (p : List Vertex) :=
  ∀ v ∈ l.point::p, cell v ∉ S

def Beats (c : Setup) (S : Set Point) (l d : Marked) (r : ℝ) (ω : Inputs) :=
  ∃ q w, c.Follows ω l d q w ∧ ∀ q' w', c.Follows ω l d q' w' → Outside S l w' → q+r/2 ≤ q'

theorem beats_iff : Beats c S l d A ω ↔
    ∃ w, Itinerary l.point d.point w ∧ ∀ w', Permitted {v | cell v ∉ S} l.point d.point w' →
      c.cost l d (walkPay c.Λ ω.1 l.point w)+A/2 ≤
        c.cost l d (walkPay c.Λ ω.1 l.point w') := by
  constructor
  · rintro ⟨q,w,hp,hq⟩
    refine ⟨w,hp.choose_spec.1.itinerary,fun w' hw' => ?_⟩
    rw [hp.pay]
    exact hq _ _ ⟨_,hw'.1.realize _ _,rfl⟩ hw'.2
  rintro ⟨w,hw,hw'⟩
  refine ⟨_,w,⟨_,hw.realize _ _,rfl⟩,fun q' w' hp he => ?_⟩
  rw [← hp.pay]
  exact hw' _ ⟨hp.choose_spec.1.itinerary,he⟩

theorem beats_mono (he : ∀ x ∈ Sᶜ, Agree η ω x) (h : ω.1 ≤ η.1) (hp : Beats c S l d A ω) :
    Beats c S l d A η := by
  obtain ⟨_,w,⟨a,hw,rfl⟩,hq⟩ := hp
  obtain ⟨a',ha',hw'⟩ := hw.mono h
  refine ⟨_,w,⟨a',hw',rfl⟩,fun q w' hh hs => ?_⟩
  apply le_trans _ (hq _ _ (hh.transfer fun v hv => he _ (hs v hv)) hs)
  apply add_le_add_left
  unfold Setup.cost Setup.corrected charge
  exact add_le_add_left (sub_le_sub
    (div_le_div_of_nonneg_right (sub_le_sub_left ha' _) c.positive.le) le_rfl) _

structure Ends where
  left : Inputs → Vertex
  right : Inputs → Vertex
  left_meas : Measurable left
  right_meas : Measurable right

namespace Ends

def first (E : Ends) (ω : Inputs) : Marked := ⟨E.left ω,0⟩
def last (E : Ends) (ω : Inputs) : Marked := ⟨E.right ω,0⟩

def Fixed (E : Ends) (S : Set Point) :=
  Uses Sᶜ E.left ∧ Uses Sᶜ E.right

def witness (E : Ends) (c : Setup) (S : Set Point) (r : ℝ) :=
  ind {ω | Beats c S (E.first ω) (E.last ω) r ω}

variable {E : Ends}

theorem unit (E : Ends) (c : Setup) (S : Set Point) (r : ℝ) : UnitTest (E.witness c S r) := by
  have hm (w : List Vertex) := measurable_cost c (A := E.first) (B := E.last) w
    E.left_meas E.right_meas measurable_const measurable_const
  apply unit_ind
  simp_rw [beats_iff]
  refine measurableSet_setOfPred.mpr (Measurable.exists fun w =>
    ((measurable_of_countable (fun z : Vertex × Vertex => Itinerary z.1 z.2 w)).comp
      (E.left_meas.prodMk E.right_meas)).and (Measurable.forall fun w' =>
    ((measurable_of_countable (fun z : Vertex × Vertex =>
      Permitted {v | cell v ∉ S} z.1 z.2 w')).comp
      (E.left_meas.prodMk E.right_meas)).imp ?_))
  exact measurableSet_setOfPred.mp (measurableSet_le ((hm w).add measurable_const) (hm w'))

theorem Fixed.eq (h : E.Fixed S) (he : ∀ x ∈ Sᶜ, Agree η ω x) :
    E.first η = E.first ω ∧ E.last η = E.last ω := by
  simp [first,last,h.1 _ _ he,h.2 _ _ he]

theorem Fixed.increasing (h : E.Fixed S) (c : Setup) (r : ℝ) :
    Increasing S (E.witness c S r) := by
  intro i hi ω η he hb
  have ho : ∀ x ∈ Sᶜ, Agree η ω x := by
    intro x hx
    have h₁ := he x (by rintro rfl; exact hx hi)
    exact ⟨h₁.1.symm,h₁.2.symm⟩
  obtain ⟨hl,hd⟩ := h.eq ho
  simp only [witness,ind_eq,mem_ofPred_eq,hl,hd]
  split
  next ha => simp [beats_mono ho (environment_le he hb) ha]
  split <;> norm_num

def Detour (E : Ends) (c : Setup) (S : Set Point) (D : Inputs → ℝ) (ω : Inputs) :=
  ∃ q w, c.Follows ω (E.first ω) (E.last ω) q w ∧ Outside S (E.first ω) w ∧
    q ≤ c.balance (E.last ω) ω - c.balance (E.first ω) ω + D ω

theorem integral (hi : Integrable D (inputs c.Λ)) (hr : 0 < A)
    (h : ∀ᵐ ω ∂inputs c.Λ, E.Detour c S D ω) :
    (∫ ω, E.witness c S A ω ∂inputs c.Λ) ≤ 2*(∫ ω, D ω ∂inputs c.Λ)/A := by
  rw [le_div_iff₀ hr,← integral_mul_const,← integral_const_mul]
  apply integral_mono_ae (((E.unit c S A).int c.Λ).mul_const A) (hi.const_mul _)
  filter_upwards [h,c.balance_le] with ω hω hb
  obtain ⟨q,w,hq,hw,hD⟩ := hω
  simp only [witness,ind_eq,mem_ofPred_eq]
  split
  · next h =>
      obtain ⟨y,p,hp,hy⟩ := h
      linarith only [hb _ _ _ _ hp,hy _ _ hq hw,hD]
  · linarith only [hD,hb _ _ _ _ hq]

theorem Fixed.win (h : E.Fixed S) (hv : V ⊆ S)
    (hb : ∀ a b q w, c.Follows ω a b q w → c.balance b ω - c.balance a ω ≤ q)
    (hp : ∃ q w, c.Follows (resample V ω ξ) (E.first ω) (E.last ω) q w ∧
      q + A/2 ≤ c.balance (E.last ω) ω - c.balance (E.first ω) ω) :
    E.witness c S A (resample V ω ξ) = 1 := by
  have he : ∀ x ∈ Sᶜ, Agree (resample V ω ξ) ω x :=
    fun _ hx => fill_inside (compl_subset_compl.mpr hv hx) _ _
  obtain ⟨hl,hd⟩ := h.eq he
  simp only [witness,ind_eq,mem_ofPred_eq,hl,hd]
  split
  · rfl
  rename_i hh
  exfalso
  apply hh
  obtain ⟨q,w,hq,hp⟩ := hp
  refine ⟨_,_,hq,fun y p hy hout => hp.trans (hb _ _ _ p ?_)⟩
  exact hy.transfer (fun x hx => he _ (hout x hx))

end Ends

end
end KPZ.Access
