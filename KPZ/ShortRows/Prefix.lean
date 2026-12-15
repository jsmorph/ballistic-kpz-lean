module

public import KPZ.ShortRows.Outcome

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates Response.Coordinates.Band

namespace Layout

variable {ι : Type} (A : Layout) (d : Data ι A.r A.D A.δ)

/-- The optimum to the prescribed endpoint also bounds the gain to every
other site, up to two connector losses. -/
structure Prefix (S : Set ℝ) (y : Input) (i : ι) (j : ℕ) (g : ℝ) : Prop where
  best : Best S A.box y (A.endPt d i 0) (A.endPt d i j) g
  cap : ∀ ⦃p h⦄, p.time = A.cut j → Reach S A.box y (A.endPt d i 0) p h → h ≤ g + 2*A.L
  error : |g - A.rate d i*j| ≤ 2*A.F

def bottom (b : Bool) := if b then 10*A.B else 4*A.L
def top (b : Bool) := if b then A.F else A.B

structure Panel (S : Set ℝ) (y : Input) (i : ι) (j : ℕ) (b : Bool) : Prop where
  gain : Reach S A.box y (A.endPt d i j) (A.endPt d i (j+1)) (A.bottom b)
  bound : ∀ ⦃x t g⦄, x.time = A.cut j → t.time = A.cut (j+1) →
    Reach S A.box y x t g → g ≤ A.top b
  recover : ∀ ⦃x t g⦄, x.time = A.cut j → t.time = A.cut (j+1) →
    Reach S A.box y x t g → g ≤ A.L ∨
      Reach S A.box y x (A.endPt d i (j+1)) (g-2*A.L)

variable {A d} {S : Set ℝ} {y z : Input} {i : ι} {j : ℕ} {g h : ℝ} {b : Bool}

theorem Prefix.copy (hp : A.Prefix d S y i j g) (hy : Regular y) (hz : Regular z)
    (he : read y (A.cut 0) (A.cut j) A.box = read z (A.cut 0) (A.cut j) A.box) :
    A.Prefix d S z i j g := by
  refine ⟨⟨hp.best.reach.copy hy hz he,fun _ hh => hp.best.bound (hh.copy hz hy he.symm)⟩,
    ?_,hp.error⟩
  intro p h he' hh
  exact hp.cap he' (hh.copy hz hy (by rw [he']; exact he.symm))

theorem Prefix.initial (hy : Coarse.Sound S y) (h₀ : A.cut 0 ∈ S)
    (hi : (A.endPt d i 0).site ∈ A.box) : A.Prefix d S y i 0 0 := by
  refine ⟨⟨Reach.empty hy h₀ hi,fun _ hh => hh.eq_time hy rfl⟩,?_,?_⟩
  · intro p g he hh
    exact (hh.eq_time hy he.symm).trans (by linarith [A.loss])
  · simpa using (show (0:ℝ) ≤ 2*A.F by linarith [A.F_pos])

theorem Prefix.increment (hp : A.Prefix d S y i j g) (hy : Coarse.Sound S y)
    (hj : A.cut j ∈ S) (ht : A.Panel d S y i j b) :
    ∃ h, Best S A.box y (A.endPt d i 0) (A.endPt d i (j+1)) h ∧
      g+A.bottom b ≤ h ∧ h ≤ g + 2*A.L + A.top b := by
  have hr := hp.best.reach.concat ht.gain hy
  obtain ⟨h,hh⟩ := hr.best hy.reg
  obtain ⟨c,l,m,he,h₁,h₂,h₃⟩ := hh.reach.split hy hj
    (A.cut_mono (Nat.zero_le j)) (A.cut_mono j.le_succ)
  exact ⟨h,hh,hh.bound hr,h₃.trans (add_le_add (hp.cap he h₁) (ht.bound he rfl h₂))⟩

theorem Prefix.step (hp : A.Prefix d S y i j g) (hy : Coarse.Sound S y)
    (hj : A.cut j ∈ S) (ht : A.Panel d S y i j b) (hb : b = true ↔ g < A.rate d i*j) :
    ∃ h, A.Prefix d S y i (j+1) h := by
  obtain ⟨h,hh,h₁,h₂⟩ := hp.increment hy hj ht
  refine ⟨h,hh,?_,?_⟩
  · intro t v he hv
    obtain ⟨c,l,m,hc,hl,hm,hle⟩ := hv.split hy hj (A.cut_mono (Nat.zero_le j))
      ((A.cut_mono j.le_succ).trans he.ge)
    rcases ht.recover hc he hm with hh' | hh'
    · have h₃ : 4*A.L ≤ A.bottom b := by
        cases b <;> simp only [bottom,↓reduceIte,Bool.false_eq_true] <;>
          linarith [A.low,A.loss]
      linarith only [h₁,h₃,hle,hh',hp.cap hc hl,A.loss]
    exact le_trans hle (by linarith only [hh.bound (hl.concat hh' hy)])
  · have ha := abs_le.mp hp.error
    push_cast
    cases b <;> simp only [bottom,top,↓reduceIte,Bool.false_eq_true,false_iff,
      true_iff,not_lt] at h₁ h₂ hb <;>
      exact abs_le.mpr ⟨by linarith [A.rate_upper d i,A.low,A.high,A.loss],
        by linarith [A.rate_lower d i,A.low,A.high,A.loss]⟩



structure Choices (A : Layout) (d : Data ι A.r A.D A.δ) (S : Set ℝ)
    (i : ι) (f : (ℕ → Bool) → Input) : Prop where
  cuts : A.Cuts S
  sound : ∀ σ, Coarse.Sound S (f σ)
  panel : ∀ σ j, j < A.K → A.Panel d S (f σ) i j (σ j)
  past : ∀ σ τ, ∀ j ≤ A.K, (∀ k < j, σ k = τ k) →
    read (f σ) (A.cut 0) (A.cut j) A.box = read (f τ) (A.cut 0) (A.cut j) A.box

variable {f : (ℕ → Bool) → Input}

private theorem Choices.partial_plan (h : A.Choices d S i f) (hj : j ≤ A.K) :
    ∃ σ, ∃ U : ℕ → ℝ, ∀ k ≤ j, A.Prefix d S (f σ) i k (U k) := by
  induction j with
  | zero =>
    refine ⟨fun _ => false, fun _ => 0,?_⟩
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    apply Prefix.initial (h.sound _) (h.cuts.panel _ (Nat.zero_le _))
    rw [endPt,A.mem_box]
    simp only [first_site]
    linarith! only [d.start_le i,A.W_pos]
  | succ j ih =>
    obtain ⟨σ,U,hU⟩ := ih (Nat.le_of_succ_le hj)
    let b := decide (U j < A.rate d i*j)
    let τ := Function.update σ j b
    have hp (k : ℕ) (hk : k ≤ j) : A.Prefix d S (f τ) i k (U k) := by
      apply (hU k hk).copy (h.sound σ).reg (h.sound τ).reg
      apply h.past σ τ k (hk.trans (Nat.le_of_succ_le hj))
      intro l hl
      exact (Function.update_of_ne (hl.trans_le hk).ne b σ).symm
    have he : τ j = true ↔ U j < A.rate d i*j := by simp [τ,b]
    obtain ⟨v,hv⟩ := (hp j le_rfl).step (h.sound _) (h.cuts.panel _ (Nat.le_of_succ_le hj))
      (h.panel _ _ hj) he
    refine ⟨τ,Function.update U (j+1) v,?_⟩
    intro k hk
    rcases hk.eq_or_lt with rfl|hk
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hk.ne]
      exact hp _ (Nat.le_of_lt_succ hk)

theorem Choices.plan (h : A.Choices d S i f) :
    ∃ σ U, A.Follows d S (f σ) i U := by
  obtain ⟨σ,U,hu⟩ := h.partial_plan le_rfl
  exact ⟨σ,U,fun j hj => (hu j hj).best,fun j hj => (hu j hj).error⟩

end Layout

end
end KPZ.ShortRows
