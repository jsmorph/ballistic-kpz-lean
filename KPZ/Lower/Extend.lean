module

public import KPZ.Lower.Grid

@[expose] public section

namespace KPZ.Lower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Junction Tests Hull Realize

def failure (c : Setup) (P : ℕ) (h K e : ℝ) (S : Set Vertex) (ω : Inputs) :=
  ∃ (x y : Point) (a b : Marked) (q : ℝ) (w : List Vertex),
    c.Available P x ω a ∧ c.Available P y ω b ∧ c.Follows ω a b q w ∧
    (∀ v ∈ a.point::w, v ∈ S) ∧
    q < line h K (c.tile b.point)-line h K (c.tile a.point)-e

def funding (P : ℕ) := 2*(2*joinBound P)*(lightRate P*37)

def unfunded (c : Setup) (P G : ℕ) (x : Point) (ω : Inputs) :=
  funding P*G < 2*funds c P x (3*offset G) ω

def loss (P : ℕ) (h K : ℝ) := 1 + 2*funding P + 26*(|h|+|K|)

def pairFail (c : Setup) (P B G : ℕ) (h K : ℝ) (x y : Point) (ω : Inputs) :=
  let l := past (offset G) x
  let r := future (offset G) y
  G ≤ span l r ∧ span l r ≤ size B*G ∧ Lattice.distance l r ≤ (size B+2)*span l r ∧
    underpaid c P (size B+2) G h K l r ω

variable {J P B G : ℕ} {x y z : Point} {h K q : ℝ} {c : Setup} {ω : Inputs}
  {a b : Marked} {w : List Vertex}

theorem loss_pos (P : ℕ) (h K : ℝ) : 0 < loss P h K := by
  have := lightRate_pos P
  have := joinBound_pos P
  unfold loss funding
  positivity

theorem line_offset (h K : ℝ) (hx : Lattice.distance x y ≤ offset G+G) :
    |line h K y-line h K x| ≤ 13*(|h|+|K|)*G := by
  exact (line_near h K hx).trans_eq (by
    simp only [offset,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring)

theorem pair_of_path (hs : Spacing J P) (hg : P+1 ≤ G)
    (ha : c.Available P x ω a) (hb : c.Available P y ω b)
    (hf : c.Follows ω a b q w) (hw : ∀ v ∈ a.point::w, v ∈ c.around z (B*G))
    (hq : q < line h K (c.tile b.point)-line h K (c.tile a.point)-loss P h K*G)
    {d e : Point} (hd : Lattice.distance d (c.tile a.point) ≤ G)
    (he : Lattice.distance e (c.tile b.point) ≤ G)
    (hu : ¬unfunded c P G d ω) (hv : ¬unfunded c P G e ω) :
    pairFail c P B G h K d e ω := by
  have ht : margin G P ≤ offset G := by unfold margin offset; omega
  have h₁ := incoming hs ht ha (Nat.le_succ_of_le hd)
  have h₂ := outgoing hs ht hb (Nat.le_succ_of_le he)
  obtain ⟨q₁,w₁,h₁,hq₁,hw₁⟩ := h₁
  obtain ⟨q₂,w₂,h₂,hq₂,hw₂⟩ := h₂
  have hd' := grid_center (show Lattice.distance z (c.tile a.point) ≤ B*G from
    hw _ List.mem_cons_self) hd
  have he' := grid_center (show Lattice.distance z (c.tile b.point) ≤ B*G from
    hw _ hf.last) he
  have hmin := grid_gap hd he (c.row_mono hf.time)
  have hmax := grid_span hd' he'
  have hG : 0 < G := by omega
  have hl := (Nat.mul_le_mul_left (size B) hmin).trans
    (Nat.mul_le_mul_right _ (Nat.le_add_right (size B) 2))
  refine ⟨hmin,(span_le _ _).trans hmax,hmax.trans hl,q₁+q+q₂,?_,?_⟩
  · refine ⟨_,_,(h₁.append hf).append h₂,le_rfl,?_⟩
    intro v hv'
    apply Setup.square_mono hl
    simp only [List.mem_cons,List.mem_append] at hv'
    rcases hv' with rfl|(h|h)|h
    · exact grid_radius hG hd' hd' (hw₁ _ List.mem_cons_self)
    · exact grid_radius hG hd' hd' (hw₁ _ (List.mem_cons_of_mem _ h))
    · exact grid_box hG hd' (hw _ (List.mem_cons_of_mem _ h))
    exact grid_radius hG hd' he' (hw₂ _ (List.mem_cons_of_mem _ h))
  have hd₀ := past_near (offset G) d
  have he₀ := future_near (offset G) e
  rw [distance_symm] at hd₀ he₀
  have hl₁ := (abs_le.mp (line_offset h K (distance_add hd₀ hd))).1
  have hl₂ := (abs_le.mp (line_offset h K (distance_add he₀ he))).2
  have hq₁' := (le_abs_self q₁).trans (hq₁.trans (le_of_not_gt hu))
  have hq₂' := (le_abs_self q₂).trans (hq₂.trans (le_of_not_gt hv))
  unfold loss at hq
  linarith only [hq,hq₁',hq₂',hl₁,hl₂]

theorem failure_cover (hs : Spacing J P) (hg : P+1 ≤ G) (z : Point) :
    {ω | failure c P h K (loss P h K*G) (c.around z (B*G)) ω} ⊆
      (⋃ i ∈ Lattice.ball 0 B, {ω | unfunded c P G (scale z G i) ω}) ∪
      (⋃ ij ∈ (Lattice.ball 0 B) ×ˢ (Lattice.ball 0 B),
        {ω | pairFail c P B G h K (scale z G ij.1) (scale z G ij.2) ω}) := by
  rintro ω ⟨x,y,a,b,q,w,ha,hb,hf,hw,hq⟩
  obtain ⟨i,hi,hd⟩ := grid_cover (by omega : 0 < G)
    (show Lattice.distance z (c.tile a.point) ≤ B*G from hw _ List.mem_cons_self)
  obtain ⟨j,hj,he⟩ := grid_cover (by omega : 0 < G)
    (show Lattice.distance z (c.tile b.point) ≤ B*G from hw _ hf.last)
  by_cases h₁ : unfunded c P G (scale z G i) ω
  · exact .inl (Set.mem_iUnion₂.mpr ⟨i,hi,h₁⟩)
  by_cases h₂ : unfunded c P G (scale z G j) ω
  · exact .inl (Set.mem_iUnion₂.mpr ⟨j,hj,h₂⟩)
  exact .inr (Set.mem_iUnion₂.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,
    pair_of_path hs hg ha hb hf hw hq hd he h₁ h₂⟩)

end
end KPZ.Lower
