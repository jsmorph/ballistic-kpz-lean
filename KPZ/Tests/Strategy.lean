module

public import KPZ.Tests.Travel

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction ProbabilityTheory

def period (c : Setup) (P t : ℕ) := after c P ∩ before c P t

variable {c : Setup} {P J T R r d t s : ℕ} {β : Type*}

theorem slab_period : slab c P T ⊆ period c P (T+buffer P) := by
  intro p hp
  refine ⟨slab_after hp,?_⟩
  have hh := hp.2
  have hb := buffer_pos P
  have hl := c.layers
  have hm : 2*((nodeRadius P:ℤ)*c.f.layers) < (buffer P:ℤ)*c.f.layers := by
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (by unfold buffer at *; omega) (by exact_mod_cast hl)
  simp only [before,Set.mem_ofPred_eq,Nat.cast_add,add_mul]
  omega

theorem period_mono (h : s ≤ t) : period c P s ⊆ period c P t :=
  Set.inter_subset_inter (Set.Subset.refl _) (before_mono h)

theorem after_shift {x : Point} {j : ℤ} (hx : x ∈ after c P) (t : ℕ) :
    x + c.base (finish t j) ∈ after c P := by
  change -((nodeRadius P:ℤ)*c.f.layers) ≤ x.1 + (t:ℤ)*c.f.layers
  exact le_add_of_le_of_nonneg hx (by positivity)

theorem adapt_after {j : Inputs → ℤ} {F : Inputs → β}
    (hj : Uses (after c P) j) (hf : Uses (after c P) F) (t : ℕ) :
    Uses (after c P) (adapt c t j F) := by
  intro ω η he
  rw [adapt,adapt,hj ω η he]
  exact hf _ _ (fun p hp => (agree_shift _ _ _ _).mpr (he _ (after_shift hp _)))

theorem adapt_period {j : Inputs → ℤ} {F : Inputs → β}
    (hj : Uses (period c P t) j) (hf : Uses (period c P s) F) :
    Uses (period c P (t+s)) (adapt c t j F) := by
  intro ω η he
  have hj' := hj.mono (period_mono (Nat.le_add_right t s)) ω η he
  rw [adapt,adapt,hj']
  refine hf _ _ (fun p hp => (agree_shift _ _ _ _).mpr (he _ ⟨after_shift hp.1 _,?_⟩))
  have hh := hp.2
  simp only [before,Set.mem_ofPred_eq,Prod.fst_add,Setup.base,finish,Nat.cast_add,add_mul] at hh ⊢
  omega

structure Strategy (c : Setup) (P t r : ℕ) where
  j : Inputs → ℤ
  q : Inputs → ℝ
  e : Inputs → ℝ
  mj : Measurable j
  mq : Measurable q
  me : Measurable e
  uj : Uses (period c P t) j
  uq : Uses (period c P t) q
  ue : Uses (after c P) e
  iq : Integrable q (inputs c.Λ)
  ie : Integrable e (inputs c.Λ)
  nonneg : ∀ ω, 0 ≤ e ω
  time : t ≤ r
  bound : ∀ ω, |j ω| ≤ (r:ℤ)
  path : ∀ ω, Travel c P ω 0 (finish t (j ω)) (q ω+e ω) (c.square 0 (r+31009))

def Policy.includeBuffer (a : Policy c P T R) (hs : Spacing J P) (ht : buffer P ≤ T) :
    Strategy c P (T+buffer P) (reach P T R) where
  j := a.j
  q := a.q
  e := a.extra
  mj := a.mj
  mq := a.mq
  me := a.extra_measurable
  uj := a.slab_j.mono slab_period
  uq := a.slab_q.mono slab_period
  ue := a.extra_uses ht
  iq := a.integrable_q
  ie := a.extra_integrable
  nonneg := a.extra_nonneg
  time := by unfold reach; omega
  bound := by
    intro ω
    have hx := (a.valid ω).1
    simp only [reach,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    omega
  path := fun ω => (a.trial hs ω).mono le_rfl (Setup.square_mono (Nat.le_add_right _ _))

namespace Strategy

variable (a : Strategy c P t r)

def meanJ := ∫ ω, (a.j ω:ℝ) ∂inputs c.Λ
def meanQ := ∫ ω, a.q ω ∂inputs c.Λ
def meanE := ∫ ω, a.e ω ∂inputs c.Λ

theorem mj_real : Measurable (fun ω => (a.j ω:ℝ)) :=
  (measurable_of_countable (fun x : ℤ => (x:ℝ))).comp a.mj

theorem bounded_j (ω : Inputs) : |(a.j ω:ℝ)| ≤ r := by exact_mod_cast a.bound ω

theorem ij : Integrable (fun ω => (a.j ω:ℝ)) (inputs c.Λ) :=
  (integrable_const (r:ℝ)).mono' a.mj_real.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact a.bounded_j ω)

theorem prior : Uses (before c P t) a.j := a.uj.mono Set.inter_subset_right

theorem ident [MeasurableSpace β] {F : Inputs → β} (h : Uses (after c P) F) (m : Measurable F) :
    IdentDistrib (adapt c t a.j F) F (inputs c.Λ) (inputs c.Λ) :=
  adapt_ident a.prior h a.mj m

theorem near (ω : Inputs) : Lattice.distance 0 (finish t (a.j ω)) ≤ r :=
  finish_near a.time (a.bound ω)

theorem meanE_nonneg : 0 ≤ a.meanE := integral_nonneg a.nonneg

theorem meanJ_bound : |a.meanJ| ≤ r :=
  abs_integral_le_integral_abs.trans ((integral_mono a.ij.abs
    (integrable_const _) a.bounded_j).trans_eq (by simp))

def empty (c : Setup) (P : ℕ) : Strategy c P 0 0 where
  j := fun _ => 0
  q := fun _ => 0
  e := fun _ => 0
  mj := measurable_const
  mq := measurable_const
  me := measurable_const
  uj := fun _ _ _ => rfl
  uq := fun _ _ _ => rfl
  ue := fun _ _ _ => rfl
  iq := integrable_const _
  ie := integrable_const _
  nonneg := fun _ => le_rfl
  time := le_rfl
  bound := fun _ => by simp
  path := fun ω => by
    rw [zero_add,show finish 0 0 = 0 by simp [finish]]
    exact Travel.wait c P ω 0 (c.around_square _ 31007 (c.node_distance P 0 ω))

end Strategy

end
end KPZ.Tests
