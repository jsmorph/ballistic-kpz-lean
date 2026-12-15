module

public import KPZ.ShortRows.Writes

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates Response.Coordinates.Band
namespace Layout.Catalogue

variable {ι : Type} {A : Layout} {d : Data ι A.r A.D A.δ} {P : A.Catalogue}
    {S : Set ℝ} {F : P.Entry → Input} {y z u v : Input} {j : ℕ} {i : ι} {σ : ι → ℕ → Bool}
    {a b : Point} {w : List Move} {f : ι → Input}

theorem single_subset (P : A.Catalogue) (d : Data ι A.r A.D A.δ)
    (σ : ι → ℕ → Bool) (i : ι) : P.single d i (σ i) ⊆ P.joint d σ :=
  fun _ h => joint_mem.mpr ⟨i,h⟩

theorem Writes.same (h : P.Writes F (P.joint d σ) y z)
    (hi : P.Writes F (P.single d i (σ i)) u v) (he : Set.EqOn y u A.scope)
    (hj : j < A.K) {m x : ℤ} (hm : ⌊A.cut j⌋ ≤ m) (hn : m < ⌈A.cut (j+1)⌉)
    (hx : |(x:ℝ)-A.pos d i j| ≤ A.R) : v (m,x) = z (m,x) := by
  let q : Tile := (m,x)
  have hr : q ∈ A.rows := panel_row hj le_rfl le_rfl hm hn
  by_cases hh : ∃ l ∈ P.joint d σ, q ∈ P.region l
  · obtain ⟨l,hl,ht⟩ := hh
    obtain ⟨t,h₁⟩ := joint_mem.mp hl
    have hj' : l.1.val = j := in_panel ht hm hn
    have he' : i = t := separate (a := l) h₁ rfl (by rw [hj']; exact hx) ht.2.2
    subst t
    exact (hi.hit h₁ ht).trans (h.hit hl ht).symm
  push Not at hh
  exact (hi.skip hr (fun l hl => hh _ (P.single_subset d σ i hl))).trans
    ((he (show q ∈ A.scope from ⟨hr.1,hr.2,node_mem hj hx⟩)).symm.trans (h.skip hr hh).symm)

theorem Writes.atom (h : P.Writes F (P.joint d σ) y z)
    (hi : ∀ i, P.Writes F (P.single d i (σ i)) u (f i)) (he : Set.EqOn y u A.scope)
    (hy : Regular y) (hz : Regular z) (hf : ∀ i, Regular (f i)) (hj : j < A.K)
    (hw : Walk S z a b w) (ha : A.front j ≤ a.time) (hb : b.time ≤ A.back j)
    (hn : w.length ≤ 1) :
    Walk S y a b w ∨ ∃ i, Walk S (f i) a b w ∧ inside A.box a.site w ∧
      |(a.site:ℝ)-A.pos d i j| ≤ A.R ∧ |(b.site:ℝ)-A.pos d i j| ≤ A.R := by
  rcases h.decision hy hz hj hw ha hb with ho|⟨l,hl,hj',x,hx,hv⟩
  · exact Or.inl ho
  obtain ⟨i,h₁⟩ := joint_mem.mp hl
  have hall {c} (hc : visits a.site w c) : |(c:ℝ)-A.pos d i j| ≤ A.R := by
    rw [← hj']
    exact near h₁ hx (dist_visit hn hc hv)
  refine .inr ⟨i,hw.copy_visits (hf i) hz ?_,inside.of_visits fun _ h => node_mem hj (hall h),
    hall (visits.start _ _),hw.stop ▸ hall (visits.finish _ _)⟩
  intro m hm hm' c hc
  exact h.same (hi i) he hj ((Int.floor_mono ((A.begins j).le.trans ha)).trans hm)
    (hm'.trans_le (Int.ceil_mono (hb.trans (A.ends j).le))) (hall hc)

theorem Writes.copy (h : P.Writes F (P.joint d σ) y z)
    (hi : ∀ i, P.Writes F (P.single d i (σ i)) u (f i)) (he : Set.EqOn y u A.scope)
    (hy : Coarse.Sound S y) (hz : Coarse.Sound S z) (hf : ∀ i, Coarse.Sound S (f i))
    (hc : A.Control S y) (hs : A.Cuts S) (hm : ∀ a, u ≤ F a) :
    A.Copy d S y z f :=
  ⟨hs,hy,hz,hf,hc,fun i => Preserves.of_below hy.reg (hf i).reg
    (fun q hq => (he hq).le.trans ((hi i).below (fun _ _ => rfl) hm q hq)),
    fun i => Preserves.of_below (hf i).reg hz.reg
      ((hi i).increase h he.symm hm (P.single_subset d σ i)),
    fun _ hj => h.outer hj,
    fun _ hj _ _ _ hw ha hb hn => h.atom hi he hy.reg hz.reg (fun i => (hf i).reg) hj hw ha hb hn⟩

end Layout.Catalogue

end
end KPZ.ShortRows
