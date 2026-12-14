module

public import KPZ.Barrier.Reach

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open scoped Classical

variable {n i j k : ℕ} {ω ν : Sample n} {Z : Zone} {φ : ℤ → ℝ} {a b r : ℝ}
  {P : Track} {x : ℤ} {S U : Set ℤ}

def Nearby (Z : Zone) (φ : ℤ → ℝ) (b r : ℝ) (ω : Sample n) :=
  ∀ i ≤ n, ∀ x y : ℤ, y ∈ Z.domain → |(y:ℝ)-x| ≤ 3*Z.radius →
    ∀ a ≤ b, Reach Z ω φ i x a → Reach Z ω φ i y (a+r/2)

theorem last_reached (h : Reach Z ω φ 0 (P.site 0) b)
    (hf : ¬ Reach Z ω φ n (P.site n) b) :
    ∃ k, k < n ∧ Reach Z ω φ k (P.site k) b ∧
      ∀ j, k < j → j ≤ n → ¬Reach Z ω φ j (P.site j) b := by
  let A := (Finset.range (n+1)).filter (fun i => Reach Z ω φ i (P.site i) b)
  have ha : A.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨by simp,h⟩⟩
  let k := A.max' ha
  have hk := Finset.mem_filter.mp (show k ∈ A from A.max'_mem ha)
  have hkn := Finset.mem_range.mp hk.1
  refine ⟨k,lt_of_le_of_ne (by omega) (fun e => hf (by simpa only [e] using hk.2)),hk.2,?_⟩
  intro j hj hj' hh
  exact hj.not_ge (A.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh⟩))

theorem next_reached (h : Nearby Z φ b r ω) (hr : 2*speed ≤ r) (ha : a ≤ b)
    (hp : Walk Z ν 0 n P) (hi : i < n)
    (hv : ¬Reach Z ω φ (i+1) (P.site (i+1)) (a+r)) :
    Z.cells (P.site i) ⊆ Z.domain \ revealed Z φ a ω ⟨i,hi⟩ := by
  intro z hz
  obtain ⟨hd,hz⟩ := Finset.mem_inter.mp hz
  refine Finset.mem_sdiff.mpr ⟨hd,?_⟩
  intro he
  obtain ⟨x,hx,hxz⟩ := Finset.mem_biUnion.mp he
  have hx' : Reach Z ω φ i x a := (Finset.mem_filter.mp hx).2
  have hy : |(P.site (i+1):ℝ)-x| ≤ 3*Z.radius := by
    have h₁ := (hp.2 i (by omega) hi).1
    have h₂ := mem_band.mp hz
    rw [abs_sub_comm] at h₂
    have h₃ := mem_band.mp (Finset.mem_inter.mp hxz).2
    linarith only [h₁,h₂,h₃,abs_sub_le (P.site (i+1):ℝ) (P.site i) x,
      abs_sub_le (P.site i:ℝ) z x]
  exact hv (((h _ hi.le _ _ (hp.1 _ (by omega) hi) hy _ ha hx').stay hi).mono (by linarith))

/-- A failure at level a+2r is forced by the complementary observations.
A proposed connection uses only unobserved cells after its last vertex of
level at most a+r, even when neighboring steps use overlapping histories. -/
theorem fresh_failure (hω : Coherent ω) (hν : Coherent ν)
    (h : Nearby Z φ b r ω) (hr : 2*speed ≤ r)
    (hs : ∀ x ∈ S, φ x ≤ 0) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : Blocked Z φ U (a+2*r) ω)
    (he : observe ((fun _ => Z.domain) \ revealed Z φ a ω) ω =
      observe ((fun _ => Z.domain) \ revealed Z φ a ω) ν) :
    ¬Success Z ν S U r := by
  rintro ⟨P,hp,h₀,h₁,hl⟩
  have hr₀ : 0 ≤ r := by linarith [speed_pos]
  have ht : Reach Z ω φ 0 (P.site 0) (a+r) :=
    reach_source (hp.1 0 le_rfl (by omega)) ((hs _ h₀).trans (add_nonneg ha hr₀))
  obtain ⟨k,hk,hk',hn⟩ := last_reached ht (hb.anti (by linarith : a+r ≤ a+2*r) _ h₁)
  have hq : Walk Z ω k n P := by
    apply (hp.sub (Nat.zero_le k) le_rfl).transfer
    intro i hi hi' hi''
    exact (agree hω hν he ⟨i,hi''⟩
      (next_reached h hr hab hp hi' (hn _ (by omega) hi'))).symm
  exact hb _ h₁ ((hk'.extend hk.le hq (hl.sub (Nat.zero_le k) le_rfl)).mono (by linarith))

end
end KPZ.Barrier
