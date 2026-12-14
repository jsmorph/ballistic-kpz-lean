module

public import KPZ.Lower.Links

@[expose] public section

namespace KPZ.Lower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Realize

variable {U : Ultrafilter ℕ} {C : ℕ → Setup} {c : Setup} {J P G H R : ℕ}
  {x y : Point} {ω : Inputs} {h K p q : ℝ}

def line (h K : ℝ) (x : Point) := h*x.2-K*x.1

def span (x y : Point) := (y.1-x.1).toNat

theorem line_near (h K : ℝ) (hx : Lattice.distance x y ≤ R) :
    |line h K y-line h K x| ≤ (|h|+|K|)*R := by
  obtain ⟨ht,hp⟩ := distance_bounds.mp hx
  have ht' : |(y.1:ℝ)-x.1| ≤ R := by exact_mod_cast ht
  have hp' : |(y.2:ℝ)-x.2| ≤ R := by exact_mod_cast hp
  rw [line,line,sub_sub_sub_comm,← mul_sub,← mul_sub,add_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hp' (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ht' (abs_nonneg _))

theorem untranslate (ht : x.1 ≤ y.1) (hd : Lattice.distance x y ≤ R*span x y)
    (hw : Travel c P ω x y q (c.square x (R*span x y))) :
    ∃ a, Feasible c P (span x y) R (shift (c.base x) ω) (y.2-x.2) a ∧ a ≤ q := by
  have hj := (distance_bounds.mp hd).2
  have hy : finish (span x y) (y.2-x.2)+x = y := by
    ext <;> simp only [finish,span,Prod.fst_add,Prod.snd_add] <;> omega
  obtain ⟨a,p,hf,hq,hv⟩ := hw
  have hu := hf.unshift (c.base x)
  have h₀ : (c.junction P x ω).shift (-c.base x) = c.junction P 0 (shift (c.base x) ω) := by
    have h := c.junction_translate P 0 x ω
    rw [zero_add] at h
    rw [h,mark_shift_back]
  have h₁ : (c.junction P y ω).shift (-c.base x) =
      c.junction P (finish (span x y) (y.2-x.2)) (shift (c.base x) ω) := by
    have h := c.junction_translate P (finish (span x y) (y.2-x.2)) x ω
    rw [hy] at h
    rw [h,mark_shift_back]
  rw [h₀,h₁] at hu
  refine ⟨a,⟨by rwa [Nat.cast_mul] at hj,_,hu,?_⟩,hq⟩
  have he : c.node P 0 (shift (c.base x) ω) = (c.node P x ω).shift (-c.base x) :=
    congrArg Marked.point h₀.symm
  intro v hm
  rw [he] at hm
  apply (c.square_shift 0 x _ v).mp
  rw [zero_add]
  rcases List.mem_cons.mp hm with rfl|hm
  · rw [Vertex.shift_add,neg_add_cancel,Vertex.shift_zero]
    exact hv _ List.mem_cons_self
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  rw [Vertex.shift_add,neg_add_cancel,Vertex.shift_zero]
  exact hv _ (List.mem_cons_of_mem _ hw)

def underpaid (c : Setup) (P R G : ℕ) (h K : ℝ) (x y : Point) (ω : Inputs) :=
  ∃ q, Travel c P ω x y q (c.square x (R*span x y)) ∧ q < line h K y-line h K x-G

theorem underpaid_subset (hG : 0 < G) (hH : 0 < H)
    (hl : G ≤ span x y) (hu : span x y ≤ H*G) (hd : Lattice.distance x y ≤ (H+2)*span x y) :
    {ω | underpaid c P (H+2) G h K x y ω} ⊆ (shift (c.base x)) ⁻¹'
      above K (1/(H:ℝ)) (span x y) (X c P (span x y) (H+2) h) := by
  rintro ω ⟨q,hw,hq⟩
  have ht : x.1 ≤ y.1 := by unfold span at hl; omega
  obtain ⟨a,ha,ha'⟩ := untranslate ht hd hw
  have hn : (span x y:ℝ) = (y.1:ℝ)-x.1 := by
    rw [← Int.cast_sub]
    exact_mod_cast (show (span x y:ℤ) = y.1-x.1 by unfold span; omega)
  have he : 1/(H:ℝ)*span x y ≤ G := by
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast hu
  unfold line at hq
  rw [hn] at he
  apply le_trans _ (ha.le_X h)
  rw [hn,Int.cast_sub]
  linarith only [he,hq,ha']

theorem pair_bound (hs : Spacing J P) (hK : Supports (U:Filter ℕ) C P h K)
    (hH : 0 < H) (hp : 0 < p) :
    ∀ᶠ G : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), ∀ x y : Point,
      G ≤ span x y → span x y ≤ H*G → Lattice.distance x y ≤ (H+2)*span x y →
      (inputs (C n).Λ).real {ω | underpaid (C n) P (H+2) G h K x y ω} ≤ p := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (maximum_tail hs hK H (show 0 < 1/(H:ℝ) by positivity) hp)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (3*P+2)] with G ht hg
  have hb : ∀ᶠ n in (U:Filter ℕ), ∀ m ∈ Finset.Icc G (H*G),
      (inputs (C n).Λ).real (above K (1/(H:ℝ)) m (X (C n) P m (H+2) h)) ≤ p :=
    (eventually_all_finset _).mpr fun m hm => hT m (ht.trans (Finset.mem_Icc.mp hm).1)
  filter_upwards [hb] with n hn
  intro x y hl hu hd
  have ha := allowed (C n) hs (show 2 ≤ H+2 by omega) (hg.trans hl)
  have hm : MeasurableSet (above K (1/(H:ℝ)) (span x y) (X (C n) P (span x y) (H+2) h)) :=
    measurableSet_le measurable_const (ha.measurable h)
  apply (measureReal_mono (underpaid_subset (by omega) hH hl hu hd) (measure_ne_top _ _)).trans
  rw [(shift_law _ _).measureReal_preimage hm.nullMeasurableSet]
  exact hn _ (Finset.mem_Icc.mpr ⟨hl,hu⟩)

end
end KPZ.Lower
