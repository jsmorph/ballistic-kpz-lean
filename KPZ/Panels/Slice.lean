module

public import KPZ.Panels.Debit

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

variable {c : Setup} {X : ℤ → ℤ} {l t u k : ℤ} {J P N : ℕ} {ω : Inputs} {a b : Marked}
  {v : Vertex}

theorem visit_column (hX : steps X) (hl : l ≤ u)
    (hk : X l ≤ k ∧ k ≤ X u ∨ X u ≤ k ∧ k ≤ X l) :
    ∃ t ∈ Finset.Icc l u, X t = k := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, u = l+n := ⟨(u-l).toNat,by omega⟩
  clear hl
  subst u
  induction n with
  | zero => exact ⟨l,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,by simpa using (show X l = k by
      simp only [Nat.cast_zero,add_zero] at hk; omega)⟩
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc] at hk ⊢
    by_cases he : X (l+n+1) = k
    · exact ⟨_,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,he⟩
    have := abs_le.mp (hX (l+n))
    obtain ⟨t,ht,ht'⟩ := ih (by omega)
    exact ⟨t,Finset.Icc_subset_Icc le_rfl (by omega) ht,ht'⟩

def colPath (c : Setup) (X : ℤ → ℤ) (t : ℤ) := X t / c.f.drift

theorem col_steps (c : Setup) (hX : steps X) : steps (colPath c X) := by
  intro t
  have := abs_le.mp (hX t)
  have h₁ := column_le c (u := pointAt X t) (v := pointAt X (t+1))
    (by simp only [pointAt,Vertex.position]; omega)
  have h₂ := column_le c (u := pointAt X (t+1)) (v := pointAt X t)
    (by simp only [pointAt,Vertex.position]; omega)
  rw [col_point,col_point] at h₁ h₂
  rw [abs_le]
  unfold colPath
  omega

theorem col_near (c : Setup) (hv : Through X v) :
    |c.column v-colPath c X (before v)| ≤ 1 := by
  have h : |v.position-(pointAt X (before v)).position| ≤ 1 := by
    cases v <;> simp only [Through,pointAt,before,Vertex.position,abs_le] at * <;> omega
  rw [abs_le] at h
  have h₁ := column_le c (u := pointAt X (before v)) (v := v) (by omega)
  have h₂ := column_le c (v := pointAt X (before v)) (u := v) (by omega)
  rw [col_point] at h₁ h₂
  rw [abs_le]
  unfold colPath
  omega

theorem col_range (hX : steps X) (c : Setup) (hl : l ≤ u) :
    ∃ i j, i ≤ j ∧ (∀ t ∈ Finset.Icc l u, i ≤ colPath c X t ∧ colPath c X t ≤ j) ∧
      ∀ k ∈ Finset.Icc i j, ∃ t ∈ Finset.Icc l u, colPath c X t = k := by
  have hne : (Finset.Icc l u).Nonempty := ⟨l,Finset.mem_Icc.mpr ⟨le_rfl,hl⟩⟩
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image _ (colPath c X) hne
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image _ (colPath c X) hne
  refine ⟨_,_,hmin b hb,fun t ht => ⟨hmin t ht,hmax t ht⟩,?_⟩
  intro k hk
  rcases le_total a b with h|h
  · obtain ⟨t,ht,hk'⟩ := visit_column (col_steps c hX) h (.inl (Finset.mem_Icc.mp hk))
    exact ⟨_,Finset.Icc_subset_Icc (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).2 ht,hk'⟩
  · obtain ⟨t,ht,hk'⟩ := visit_column (col_steps c hX) h (.inr (Finset.mem_Icc.mp hk))
    exact ⟨_,Finset.Icc_subset_Icc (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp ha).2 ht,hk'⟩

def bandAt (J : ℕ) (c : Setup) (a : Marked) := c.row a.point + 3*J

theorem slice (hX : steps X) (ha : Active c P ω X N a) (hb : Active c P ω X N b)
    (ht : a.point.height ≤ b.point.height) (hr : index c b ≤ index c a + 6*J) :
    ∃ (i j : ℤ) (w : Piece c J P (bandAt J c a) i j ω),
      i ≤ j ∧ w.a = a ∧ w.b = b ∧ w.q = debit c X ω b-debit c X ω a ∧
      ∀ k ∈ Finset.Icc i j, (bandAt J c a,k) ∈ cells c X N (4*J) := by
  have hu := before_le ht
  obtain ⟨i,j,hij,h₁,h₂⟩ := col_range hX c hu
  obtain ⟨p,hp,hp'⟩ := debit_follows hX c ω (a := a) (b := b) ha.1.2 hb.1.2 ha.2.1 ht
  have he := c.row_mono ht
  have h₃ := ha.row
  have h₄ := hb.row
  have hv : ∀ v ∈ a.point::p, inside c P i j v := by
    intro v hv
    obtain ⟨hx,hy⟩ := hp.between hv
    have hn := h₁ (before v) (Finset.mem_Icc.mpr ⟨before_le hx,before_le hy⟩)
    have hm := abs_le.mp (col_near c (hp' _ hv))
    unfold inside depth
    omega
  let w : Piece c J P (bandAt J c a) i j ω := ⟨a,b,_,p,ha.1.1,hb.1.1,hp,
    by rw [bandAt,abs_le]; omega,by rw [bandAt,abs_le]; omega,hv⟩
  refine ⟨i,j,w,hij,rfl,rfl,rfl,?_⟩
  intro k hk
  obtain ⟨t,ht,hk'⟩ := h₂ k hk
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp ht
  apply mem_thick.mpr
  refine ⟨tileAt c X t,Finset.mem_image.mpr ⟨t,Finset.mem_Icc.mpr
    ⟨by simpa [layer] using ha.inside.1.trans hl,hu.trans hb.inside.2⟩,rfl⟩,?_⟩
  have hx := moment_mono c hl
  have hy := moment_mono c hu
  rw [← row_moment] at hx hy
  change Lattice.distance (moment c t,colPath c X t) (bandAt J c a,k) ≤ 4*J
  rw [distance_bounds,hk']
  simp only [bandAt,abs_le]
  omega

end
end KPZ.Panels
