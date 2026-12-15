module

public import KPZ.ShortRows.Centers

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Response Response.Coordinates

namespace Layout.Catalogue

variable {A : Layout} (P : A.Catalogue) {S : Set ℝ} {C ε : ℝ}

structure System (S : Set ℝ) (C ε : ℝ) where
  cost : P.Entry → ℝ
  le : ∀ i, cost i ≤ C
  op : ∀ i, P.Change S i (cost i)
  cuts : A.Cuts S
  original : Set Input
  measurable : MeasurableSet original
  depends : Depends A.rows original
  bound : law.real originalᶜ ≤ ε
  valid : ∀ y ∈ original, Coarse.Sound S y → A.Control S y ∧ A.Connect S y
  test : P.Entry → Set Input
  measured : ∀ i, MeasurableSet (test i)
  localTest : ∀ i, Depends A.rows (test i)
  fail : ∀ i, (law.prod noiseLaw).real ((op i).add.act ⁻¹' (test i)ᶜ) ≤ ε
  cap : ∀ i, ∀ y ∈ test i, P.Cap S i y

variable {P}

theorem Change.test_bound {i : P.Entry} (op : P.Change S i C) (hc : 0 ≤ C)
    {G : Set Input} (hm : MeasurableSet G) (he : C*law.real Gᶜ ≤ ε) :
    (law.prod noiseLaw).real (op.add.act ⁻¹' Gᶜ) ≤ ε := by
  have h := op.density Gᶜ
  rw [Measure.map_apply op.add.measurable hm.compl,smul_apply,smul_eq_mul] at h
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at hr
  exact hr.trans he

theorem System.prepared (c : P.System S C ε) {y : Input} {v : P.Entry → Noise}
    (hy : Coarse.Sound S y) (hg : y ∈ c.original)
    (hm : ∀ i, y ≤ (c.op i).add.act (y,v i))
    (he : ∀ i, (c.op i).add.act (y,v i) ∈ (c.op i).event)
    (hr : ∀ i, Regular ((c.op i).add.act (y,v i)))
    (ht : ∀ i, (c.op i).add.act (y,v i) ∈ c.test i) :
    P.Prepared S y (fun i => (c.op i).add.act (y,v i)) :=
  ⟨c.cuts,hy,(c.valid y hg hy).1,(c.valid y hg hy).2,hr,fun i => (c.op i).add.support _ _,hm,
    fun i => (c.op i).force (hr i) (he i),fun i => c.cap i _ (ht i)⟩

end Layout.Catalogue

namespace Recipe

variable {D δ H e u : ℝ} {K : ℕ} {s r : ℝ≥0} {P : Recipe D} {S : Set ℝ}

def feeBound (P : Recipe D) (K : ℕ) := max (P.expense K false) (P.expense K true)

def risk (P : Recipe D) (K : ℕ) := P.C*exp (-base K)

theorem cost_le (P : Recipe D) (K : ℕ) (b : Bool) : P.expense K b ≤ P.feeBound K := by
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem fee_ge (P : Recipe D) (K : ℕ) : 1 ≤ P.feeBound K :=
  (one_le_exp_iff.mpr (mul_nonneg P.positive.le (sq_nonneg (P.target K false)))).trans
    (P.cost_le K false)

theorem Ready.cuts (h : P.Ready δ H e K s r) (g : Integral s u)
    (hS : ∀ i : ℤ, (i:ℝ) ∈ S) : (h.layout u).Cuts S := by
  obtain ⟨m,hm⟩ := g.start
  obtain ⟨l,hl⟩ := g.step
  have he (j : ℕ) : (h.layout u).cut j = ((m+j*(4*l):ℤ):ℝ) := by
    change u + j*(s:ℝ) = _
    push_cast
    rw [hm,hl]
  constructor
  · intro j _; rw [he]; exact hS _
  · intro j _
    have ht : (h.layout u).front j = ((m+j*(4*l)+l:ℤ):ℝ) := by
      rw [Layout.front,he]
      change _ + (s:ℝ)/4 = _
      rw [hl]
      push_cast
      ring
    rw [ht]; exact hS _
  · intro j _
    have ht : (h.layout u).back j = ((m+j*(4*l)+3*l:ℤ):ℝ) := by
      rw [Layout.back,he]
      change _ + 3*(s:ℝ)/4 = _
      rw [hl]
      push_cast
      ring
    rw [ht]; exact hS _

theorem Ready.change (h : P.Ready δ H e K s r) (g : Integral s u)
    (hc : (h.layout u).Cuts S) (a : (h.catalogue g).Entry) :
    Nonempty ((h.catalogue g).Change S a (P.expense K a.2.2)) := by
  apply Layout.Catalogue.change (h.loops _) hc
    (show P.width*spatialWidth s ≤ (⌈P.width*spatialWidth s⌉₊:ℝ) from Nat.le_ceil _)
    _ (h.enough.target _)
  have ht := h.enough.grow
  have hs := beta_pos s
  have hh := zero_lt_one.trans_le h.enough.score
  change (if a.2.2 then 10*(P.score (P.next (base K))*beta s)
    else 4*(P.score (base K)*beta s)) + 2*(P.score (base K)*beta s) ≤ P.target K a.2.2*beta s
  cases a.2.2 <;> simp only [target,level,↓reduceIte,Bool.false_eq_true] <;>
    linarith only [mul_le_mul_of_nonneg_right ht hs.le,mul_pos hh hs]

theorem Ready.system (h : P.Ready δ H e K s r) (g : Integral s u)
    (hS : ∀ i : ℤ, (i:ℝ) ∈ S) (hs : S.Countable) (hy : ∀ᵐ y ∂law, Annulus.Sampled S y) :
    Nonempty ((h.catalogue g).System S (P.feeBound K) (P.risk K)) := by
  let A := h.layout u
  have hc := h.cuts g hS
  have hlo := log_le h.span.count h.enough.huge h.span.pos h.span.stop
  have he (Y : ℝ) (h₁ : base K ≤ Y) (h₂ : Y ≤ P.post K true) :=
    Estimates.test (A := A) h.estimates hs hy (hlo.trans h₁)
      (h.enough.one.trans h₁) ((mul_le_mul_of_nonneg_left h₂
        (zero_le_one.trans P.constant)).trans h.duration)
  obtain ⟨G,hG,hG',hb,hv⟩ := he _ le_rfl (h.enough.post true).1
  let f (a : (h.catalogue g).Entry) := (h.change g hc a).some
  have ht (a : (h.catalogue g).Entry) :=
    he _ (h.enough.post a.2.2).1 (h.enough.post a.2.2).2
  choose E hE hE' hr hh using ht
  refine ⟨fun a => P.expense K a.2.2,fun a => P.cost_le K _,f,hc,G,hG,hG',hb,?_,
    E,hE,hE',?_,?_⟩
  · intro y hg hs'
    have hu := hv y hg
    have hR : 1 ≤ A.R := one_le_mul_of_one_le_of_one_le P.reach_ge h.wide
    exact ⟨hu.control rfl hs' le_rfl,hu.connect rfl hs' le_rfl hc hR (mul_assoc _ _ _).ge⟩
  · intro a
    apply (f a).test_bound (exp_pos _).le (hE a)
    exact (mul_le_mul_of_nonneg_left (hr a) (exp_pos _).le).trans (h.enough.prob _)
  · intro a y ht
    apply (hh a y ht).cap rfl a
    cases a.2.2 <;> exact le_rfl

end Recipe

end
end KPZ.ShortRows
