module

public import KPZ.Fields.Modulus
public import KPZ.Fields.Rectangle

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

variable {t : ℝ≥0} {j x y : ℤ} {ω : Slice} {D e : ℝ}

def NearTest (t : ℝ≥0) (x y : ℤ) (e : ℝ) (ω : Slice) : Prop :=
  |((y : ℝ)-x)/t| ≤ 1/2 → shapeCost t x y < (t : ℝ)^(3/4 : ℝ) →
    |Q0 t x y ω - shapeCost t x y| ≤ shapeCost t x y / 8 + e

/-- Pointwise relative comparison, restricted to sublinear shape cost. -/
def PointTail : Prop :=
  ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
    ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ → ∀ y : ℤ,
      (clocks t).real {ω | ¬NearTest t 0 y (C * beta t * u^p) ω} ≤ C * exp (-u)

def Tile (t : ℝ≥0) (j : ℤ) (e : ℝ) (ω : Slice) : Prop :=
  SmallOn (fun a b => Q0 t a b ω) (cell (cellSize t) 0) e ∧
  SmallOn (fun a b => Q0 t a b ω) (cell (cellSize t) j) e ∧
  ∀ a ∈ corners (cellSize t) 0, ∀ b ∈ corners (cellSize t) j, NearTest t a b e ω

def Wide (t : ℝ≥0) (ω : Slice) : Prop :=
  ConeAccurate t 2 (1/2) ((1/8)*(t : ℝ)^(3/4 : ℝ)) ω

private theorem tile_pair (hx : x ∈ cell (cellSize t) 0)
    (hy : y ∈ cell (cellSize t) j) (hz : |((y : ℝ)-x)/t| ≤ 1/4)
    (hs : CellShape t (1/8) D)
    {a b : ℤ} (ha : a ∈ cell (cellSize t) 0) (hb : b ∈ cell (cellSize t) j) :
    |(a : ℝ)| ≤ 2*t ∧ |(b : ℝ)| ≤ 2*t ∧ |((b : ℝ)-a)/t| ≤ 1/2 := by
  have hv := (hs hx hy ha hb hz).1
  have h₁ := cellSize_mem ha
  have h₂ : |(a : ℝ)| ≤ t :=
    (abs_of_nonneg h₁.1).le.trans (h₁.2.le.trans (spatialWidth_le _))
  have ht : 0 < (t : ℝ) := lt_of_le_of_lt h₁.1 (h₁.2.trans_le (spatialWidth_le _))
  refine ⟨by linarith,?_,hv⟩
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht] at hv
  linarith [abs_sub_abs_le_abs_sub (b : ℝ) a]

private theorem tile_monge (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x) (hw : Wide t ω)
    (hx : x ∈ cell (cellSize t) 0) (hy : y ∈ cell (cellSize t) j)
    (hz : |((y : ℝ)-x)/t| ≤ 1/4) (hs : CellShape t (1/8) D) :
    MongeOn (fun a b => Q0 t a b ω) (cell (cellSize t) 0 ∪ cell (cellSize t) j) := by
  apply Q0_monge_on hc hd
  intro a ha b hb
  have hA : |(a : ℝ)| ≤ 2*t := by
    rcases Finset.mem_union.mp ha with h|h
    · exact (tile_pair hx hy hz hs h hy).1
    · exact (tile_pair hx hy hz hs hx h).2.1
  have hB : |((b : ℝ)-a)/t| ≤ 1/2 := by
    rcases Finset.mem_union.mp ha with h|h <;> rcases Finset.mem_union.mp hb with g|g
    · exact (hs hx hx h g (by simp)).1
    · exact (hs hx hy h g hz).1
    · rw [abs_div,abs_sub_comm,← abs_div]
      exact (hs hx hy g h hz).1
    · exact (hs hy hy h g (by simp)).1
  exact (AccuratePair.iff.mp (hw a b hA hB)).1

theorem shapeCost_nonneg (hz : |((y : ℝ)-x)/t| ≤ 1) : 0 ≤ shapeCost t x y :=
  mul_nonneg t.coe_nonneg (loss_nonneg hz)

theorem Tile.accurate (ht : 0 < t) (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x)
    (hw : Wide t ω) (hx : x ∈ cell (cellSize t) 0) (hy : y ∈ cell (cellSize t) j)
    (hz : |((y : ℝ)-x)/t| ≤ 1/4) (hs : CellShape t (1/8) D)
    (hD : 0 < D) (he : 0 ≤ e) (h : Tile t j e ω) :
    AccuratePair t x y (shapeCost t x y / 3 + 2*D*beta t + 5*e) ω := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hm := tile_monge hc hd hw hx hy hz hs
  have hf : passageScore x y ω ≠ ⊥ :=
    (AccuratePair.iff.mp (hw x y (tile_pair hx hy hz hs hx hy).1 (by linarith))).1
  apply AccuratePair.iff.mpr
  refine ⟨hf,?_⟩
  rw [show shapeCost t x y / 3 + 2*D*beta t + 5*e =
    (shapeCost t x y / 3 + 2*D*beta t + e) + 2*e + 2*e by ring]
  apply hm.rectangle h₁ h₂ hx hy
  intro a ha b hb
  have hA := corners_subset (cellSize_pos ht) _ ha
  have hB := corners_subset (cellSize_pos ht) _ hb
  obtain ⟨hv,hu,hl⟩ := hs hx hy hA hB hz
  have hh : |Q0 t a b ω - shapeCost t a b| ≤ shapeCost t a b / 8 + e := by
    rcases lt_or_ge (shapeCost t a b) ((t : ℝ)^(3/4 : ℝ)) with hr|hr
    · exact h₃ _ ha _ hb hv hr
    have hb' := (AccuratePair.iff.mp (hw a b (tile_pair hx hy hz hs hA hB).1 hv)).2
    linarith only [hb',he,hr]
  have hS := shapeCost_nonneg (show |((y : ℝ)-x)/t| ≤ 1 by linarith)
  have hT := shapeCost_nonneg (show |((b : ℝ)-a)/t| ≤ 1 by linarith)
  rw [abs_le]
  constructor <;> linarith only [hu,hl,abs_le.mp hh,hS,hT,mul_pos hD (beta_pos t)]

end
end KPZ.Fields
