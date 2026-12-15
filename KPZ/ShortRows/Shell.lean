module

public import KPZ.ShortRows.Dyadic

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Shell

namespace Recipe

variable {D δ H e η : ℝ} {P : Recipe D} {m ℓ : ℕ}

structure Config (P : Recipe D) (δ H e : ℝ) (m ℓ : ℕ) : Prop where
  large : m+3 ≤ ℓ
  ready : ∀ i : Row, P.Ready δ H e (2^m) (i.scale m ℓ) (2^ℓ)

theorem parameters (P : Recipe D) (hδ : 0 < δ) (hd : δ ≤ 1) (hH : D+1 ≤ H)
    (he : 0 < e) (hf : 20*e ≤ δ) (hη : 0 < η) :
    ∃ m : ℕ, 16*((1+count D (2^m):ℝ)*P.risk (2^m)) ≤ η ∧
      ∀ᶠ ℓ : ℕ in atTop, P.Config δ H e m ℓ := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  obtain ⟨m,h₁,h₂⟩ := ((ht.eventually (P.ready hδ hd hH he hf)).and
    (ht.eventually (P.counts_small (show 0 < η/16 by positivity)))).exists
  refine ⟨m,by unfold risk; linarith only [h₂],?_⟩
  have ha := eventually_all.mpr fun i : Row => (i.scale_large m).eventually h₁
  filter_upwards [ha,eventually_ge_atTop (m+3)] with ℓ h hl
  refine ⟨hl,fun i => h i _ ?_ ?_⟩
  · rw [i.span (by omega)]
    push_cast
    split <;> linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) ℓ]
  · rw [mul_assoc,i.span (by omega)]
    push_cast
    split <;> linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) ℓ]

namespace Config

variable (h : P.Config δ H e m ℓ)

def layout (i : Row) := (h.ready i).layout (i.start (2^ℓ))

theorem last (i : Row) : (h.layout i).cut (h.layout i).K = i.stop (2^ℓ) := by
  change i.start (2^ℓ) + ((2^m:ℕ):ℝ)*(i.scale m ℓ:ℝ) = i.stop (2^ℓ)
  rw [i.span (show m+1 ≤ ℓ by have := h.large; omega)]
  cases i <;> simp [Row.start,Row.stop,Row.inner] <;> ring

def cat (i : Row) : (h.layout i).Catalogue :=
  (h.ready i).catalogue (i.integral h.large)

theorem covers {i : Row} {q : Tile} (hq : q ∈ (h.layout i).rows) :
    q ∈ region ℓ ∪ region (ℓ+1) ∧ q ∈ Shell.band (2^(ℓ+1)) ∧
      (q ∈ Shell.band (2^ℓ) ↔ i.inner = true) := by
  rw [Layout.rows,Layout.cut_zero,h.last] at hq
  exact i.cover (by have := h.large; omega) hq

theorem disjoint : Pairwise fun i j => Disjoint (h.layout i).rows (h.layout j).rows := by
  intro i j hn
  apply Set.disjoint_left.mpr
  intro q h₁ h₂
  rw [Layout.rows,Layout.cut_zero,h.last] at h₁ h₂
  exact hn (i.separate (q := q) (ℓ := ℓ) (by have := h.large; omega) h₁ h₂)

variable {w : Window} (hw : ⌊(D+1)*spatialWidth (2^ℓ)⌋₊ ≤ w.width)

include hw in
theorem width {q : Tile} {i : Row} (hq : q ∈ (h.layout i).scope) :
    q.2 ∈ window 0 w.width :=
  mem_window.mpr ((mem_window.mp hq.2.2).trans hw)

include hw in
theorem side (hr : w.radius = 2^ℓ) (i : Row) :
    (h.layout i).scope ⊆ if i.inner then w.box else w.boxᶜ := by
  intro q hq
  have ht := (h.covers (i := i) (q := q) ⟨hq.1,hq.2.1⟩).2.2
  split
  · rename_i hi
    rw [Window.box,hr]
    exact ⟨(ht.mpr hi).1,(ht.mpr hi).2,h.width hw hq⟩
  · rename_i hi
    rw [Window.box,hr]
    exact fun h' => hi (ht.mp ⟨h'.1,h'.2.1⟩)

def rows (ℓ : ℕ) := region ℓ ∪ region (ℓ+1)

def scope (ℓ : ℕ) (w : Window) := rows ℓ ∩ cylinder (2^(ℓ+1)) w.width

def bundle (hr : w.radius = 2^ℓ) {S : Set ℝ} (ha : ∀ i : ℤ, (i:ℝ) ∈ S)
    (hs : S.Countable) (hy : ∀ᵐ y ∂law, Annulus.Sampled S y)
    (hw : ⌊(D+1)*spatialWidth (2^ℓ)⌋₊ ≤ w.width) :
    Bundle (rows ℓ) (scope ℓ w) w.box S (P.feeBound (2^m)) (P.risk (2^m)) where
  layout := h.layout
  cat := h.cat
  sys i := ((h.ready i).system (i.integral h.large) ha hs hy).some
  rows _ _ hq := (h.covers hq).1
  scope i q hq := by
    have ht := h.covers (i := i) (q := q) ⟨hq.1,hq.2.1⟩
    exact ⟨ht.1,ht.2.1.1,ht.2.1.2,h.width hw hq⟩
  small := Set.inter_subset_left
  disjoint := h.disjoint
  side := h.side hw hr

end Config
end Recipe

end
end KPZ.ShortRows
