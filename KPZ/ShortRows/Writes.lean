module

public import KPZ.ShortRows.Catalogue

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates Response.Coordinates.Band
namespace Layout

variable {ι : Type} {A : Layout} {d : Data ι A.r A.D A.δ}

theorem panel_row {j : ℕ} (hj : j < A.K) {a b : ℝ} {m x : ℤ}
    (ha : A.cut j ≤ a) (hb : b ≤ A.cut (j+1)) (hm : ⌊a⌋ ≤ m) (hn : m < ⌈b⌉) :
    (m,x) ∈ A.rows :=
  ⟨(Int.floor_mono ((A.cut_mono (Nat.zero_le _)).trans ha)).trans hm,
    hn.trans_le (Int.ceil_mono (hb.trans (A.cut_mono hj)))⟩

theorem node_mem {i : ι} {j : ℕ} (hj : j < A.K) {x : ℤ}
    (h : |(x:ℝ)-A.pos d i j| ≤ A.R) : x ∈ A.box := by
  rw [A.mem_box]
  linarith only [A.pos_le d i hj.le,(abs_sub_abs_le_abs_sub _ _).trans h,A.R_le]

namespace Catalogue

variable (P : A.Catalogue)

/-- The selected entries overwrite disjoint rectangles of the input row. -/
structure Writes (F : P.Entry → Input) (I : Finset P.Entry) (y z : Input) : Prop where
  hit : ∀ ⦃a⦄, a ∈ I → Set.EqOn z (F a) (P.region a)
  skip : ∀ ⦃q⦄, q ∈ A.rows → (∀ a ∈ I, q ∉ P.region a) → z q = y q

variable {P} {S : Set ℝ} {F : P.Entry → Input} {I J : Finset P.Entry}
    {y z u v : Input} {j : ℕ} {i : ι} {σ τ : ℕ → Bool}
    {a b : Point} {w : List Move}

theorem Writes.outer (h : P.Writes F I y z) (hj : j < A.K) :
    read y (A.cut j) (A.front j) = read z (A.cut j) (A.front j) ∧
    read y (A.back j) (A.cut (j+1)) = read z (A.back j) (A.cut (j+1)) := by
  constructor
  · funext B
    apply local_read
    intro m hm hn x _
    exact (h.skip (panel_row hj le_rfl ((A.middle j).trans (A.ends j).le) hm hn)
      (fun _ _ hg => before hg hm hn)).symm
  · funext B
    apply local_read
    intro m hm hn x _
    exact (h.skip (panel_row hj ((A.begins j).le.trans (A.middle j)) le_rfl hm hn)
      (fun _ _ hg => after hg hm hn)).symm

theorem Writes.below (h : P.Writes F I y z) (he : Set.EqOn y u A.scope)
    (hf : ∀ a, u ≤ F a) : Below A.scope y z := by
  intro q hq
  by_cases hh : ∃ a ∈ I, q ∈ P.region a
  · obtain ⟨a,ha,hr⟩ := hh
    rw [h.hit ha hr,he hq]
    exact hf a q
  rw [h.skip (show q ∈ A.rows from ⟨hq.1,hq.2.1⟩) (by simpa using hh)]

theorem Writes.increase (h : P.Writes F I y z) (h' : P.Writes F J u v)
    (he : Set.EqOn y u A.scope) (hf : ∀ a, y ≤ F a) (hsub : I ⊆ J) :
    Below A.scope z v := by
  intro q hq
  by_cases hh : ∃ a ∈ I, q ∈ P.region a
  · obtain ⟨a,ha,hr⟩ := hh
    rw [h.hit ha hr,h'.hit (hsub ha) hr]
  rw [h.skip (show q ∈ A.rows from ⟨hq.1,hq.2.1⟩) (by simpa using hh),he hq]
  exact h'.below he.symm hf q hq

theorem Writes.panel (h : P.Writes F (P.single d i σ) y z)
    (hf : ∀ a, Set.EqOn y (F a) (P.region a)ᶜ)
    (j : Fin A.K) : ∀ ⦃q : Tile⦄, ⌊A.cut j.val⌋ ≤ q.1 → q.1 < ⌈A.cut (j.val+1)⌉ →
      z q = F (P.entry d i σ j) q := by
  intro q hl hr
  by_cases hd : q ∈ P.region (P.entry d i σ j)
  · exact h.hit (P.entry_mem d i σ j) hd
  rw [h.skip _ _,hf _ hd]
  · exact panel_row j.isLt le_rfl le_rfl hl hr
  intro b hb hg
  have he : b.1 = j := Fin.ext (in_panel hg hl hr)
  exact hd (by rwa [← he,← entry_eq hb])

theorem Writes.past (h : P.Writes F (P.single d i σ) y z)
    (h' : P.Writes F (P.single d i τ) y u) (hj : j ≤ A.K)
    (he : ∀ k < j, σ k = τ k) :
    read z (A.cut 0) (A.cut j) A.box = read u (A.cut 0) (A.cut j) A.box := by
  apply local_read
  intro m hm hn x hx
  have hsub {α β : ℕ → Bool}
      (he : ∀ k < j, α k = β k) : ∀ b ∈ P.single d i α, (m,x) ∈ P.region b →
        b ∈ P.single d i β := by
    intro b hb ht
    have hl : b.1.val < j := lt_of_not_ge fun h => hn.not_ge (later ht h)
    have hg : P.entry d i α b.1 = P.entry d i β b.1 := by simp [entry,he _ hl]
    exact ((entry_eq hb).trans hg).symm ▸ P.entry_mem d i β b.1
  by_cases hh : ∃ b ∈ P.single d i σ, (m,x) ∈ P.region b
  · obtain ⟨b,hb,hr⟩ := hh
    rw [h.hit hb hr,h'.hit (hsub he b hb hr) hr]
  have hr : (m,x) ∈ A.rows := ⟨hm,hn.trans_le (Int.ceil_mono (A.cut_mono hj))⟩
  rw [h.skip hr (by simpa using hh),h'.skip hr]
  intro b hb ht
  exact hh ⟨b,hsub (fun _ hk => (he _ hk).symm) b hb ht,ht⟩

theorem Writes.decision (h : P.Writes F I y z) (hy : Regular y) (hz : Regular z)
    (hj : j < A.K) (hw : Walk S z a b w) (ha : A.front j ≤ a.time) (hb : b.time ≤ A.back j) :
    Walk S y a b w ∨ ∃ l ∈ I, l.1.val = j ∧ ∃ x ∈ window l.2.1.val P.radius,
      visits a.site w x := by
  by_cases he : ∃ l ∈ I, l.1.val = j ∧ ∃ x ∈ window l.2.1.val P.radius, visits a.site w x
  · exact Or.inr he
  left
  apply hw.copy_visits hy hz
  intro m hm hn x hx
  have hu := (A.begins j).le.trans ha
  have hv := hb.trans (A.ends j).le
  refine (h.skip (panel_row hj hu hv hm hn) ?_).symm
  intro l hl ht
  exact he ⟨l,hl,in_panel ht ((Int.floor_mono hu).trans hm)
    (hn.trans_le (Int.ceil_mono hv)),x,ht.2.2,hx⟩

end Catalogue
end Layout

end
end KPZ.ShortRows
