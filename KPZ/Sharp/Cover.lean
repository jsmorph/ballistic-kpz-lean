module

public import KPZ.Sharp.Straight

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower Comparison Savings

def axis (g : Grid) (c : Setup) (v : Vertex) := space c v - g.speed*time c v

def lineAt (g : Grid) (c : Setup) (X : ℤ → ℤ) (i : ℕ) : Corner :=
  (axis g c (siteAt c X i),i)

def shear (g : Grid) (t : ℝ) := g.speed*t

def padding (d : ℕ) := 5*(d+1:ℝ)

def Bound (g : Grid) (c : Setup) (X : ℤ → ℤ) (N : ℕ) (F : ℕ → ℝ) :=
  ∀ i j, i ≤ j → j ≤ N → ∀ v w, Here c X i j v → Here c X i j w →
    |ordinate g c w-ordinate g c v| ≤ F j-F i

variable {g : Grid} {c : Setup} {X : ℤ → ℤ} {N d i j : ℕ} {E : ℝ} {F : ℕ → ℝ}
  {p : Point} {v w : Vertex}

theorem axis_eq (g : Grid) (c : Setup) (v : Vertex) :
    (1-g.s)/2 * axis g c v = -ordinate g c v := by
  rw [ordinate_eq,axis]
  ring

theorem Bound.axis_le (h : Bound g c X N F) (hi : i ≤ j) (hj : j ≤ N)
    (hv : Here c X i j v) (hw : Here c X i j w) :
    |axis g c w - axis g c v| ≤ 3*(F j-F i) := by
  have he := h _ _ hi hj _ _ hv hw
  have h₁ := mul_le_mul_of_nonneg_right
    (show 1/3 ≤ (1-g.s)/2 by linarith [g.s_le]) (abs_nonneg (axis g c w-axis g c v))
  rw [← abs_of_pos (half_pos g.remaining),← abs_mul,mul_sub,axis_eq,axis_eq,
    neg_sub_neg,abs_sub_comm (ordinate g c v)] at h₁
  linarith only [he,h₁]

theorem cell_site (hp : p ∈ Panels.segment c X i j) :
    ∃ v, Here c X i j v ∧ p = c.tile v := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
  have h := Finset.mem_Icc.mp ht
  exact ⟨pointAt X t,⟨rfl,mul_le_mul_of_nonneg_left h.1 (by norm_num),
    mul_le_mul_of_nonneg_left h.2 (by norm_num)⟩,rfl⟩

theorem cell_distance (hp : Lattice.distance (c.tile v) p ≤ d) :
    |(p.1:ℝ)-time c v| ≤ d+1 ∧ |(p.2:ℝ)-space c v| ≤ d+1 := by
  rw [distance_bounds] at hp
  have ht : |(p.1:ℝ)-c.row v| ≤ d := by exact_mod_cast hp.1
  have hx : |(p.2:ℝ)-c.column v| ≤ d := by exact_mod_cast hp.2
  rw [abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [time_bounds c v,space_bounds c v,
    abs_le.mp ht,abs_le.mp hx]

theorem Bound.shear_near (h : Bound g c X N F) (h₁ : i ≤ j) (h₂ : j ≤ N) (h₃ : j ≤ i+1)
    (hp : p ∈ thick d (Panels.segment c X i j)) :
    |(coords true (shear g) p).2 - i| ≤ padding d ∧
    |(coords true (shear g) p).1 - (lineAt g c X i).1| +
      |(coords true (shear g) p).2-i| ≤ padding d + 3*(F j-F i) := by
  obtain ⟨q,hq,hq'⟩ := mem_thick.mp hp
  obtain ⟨v,hv,rfl⟩ := cell_site hq
  obtain ⟨ht,hx⟩ := cell_distance hq'
  have ht' : |(p.1:ℝ)-i| ≤ d+2 := by
    have hh : (j:ℝ) ≤ i+1 := by exact_mod_cast h₃
    rw [abs_le]
    constructor <;> linarith only [here_bounds hv,abs_le.mp ht,hh]
  have hx' := h.axis_le h₁ h₂ (at_here c X le_rfl h₁) hv
  have he := (mul_le_mul_of_nonneg_left ht g.speed_pos.le).trans
    (mul_le_mul_of_nonneg_right g.speed_le (by positivity))
  rw [← abs_of_pos g.speed_pos,← abs_mul] at he
  change |(p.1:ℝ)-i| ≤ padding d ∧
    |(p.2:ℝ) - g.speed*p.1 - axis g c (siteAt c X i)| + |(p.1:ℝ)-i| ≤ _
  unfold padding
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) d],?_⟩
  rw [← le_sub_iff_add_le,abs_le]
  have hu := abs_le.mp hx'
  unfold axis at *
  constructor <;> linarith only [hu,abs_le.mp he,abs_le.mp hx,ht',
    Nat.cast_nonneg (α := ℝ) d]

theorem Bound.cover (h : Bound g c X N F) (hm : Monotone F) {S : Finset Point} {u z : ℝ}
    (hi : i ≤ N)
    (hs : Cover (coords true (shear g)) (padding d) (lineAt g c X i) u z S) :
    Cover (coords true (shear g)) (padding d) (lineAt g c X 0)
      (u+15*(F i-F 0)) (z+i) (cells c X i d ∪ S) := by
  induction i generalizing S u z with
  | zero =>
    have h₀ := Panels.sweep (W := cells c X 0 d) hs (le_refl (0:ℝ))
      (fun _ hp => by simpa [lineAt] using h.shear_near le_rfl hi (by omega) hp)
    simpa [lineAt] using h₀
  | succ i ih =>
    have hx : |(lineAt g c X (i+1)).1-(lineAt g c X i).1| ≤ 3*(F (i+1)-F i) :=
      h.axis_le (Nat.le_succ _) hi (at_here c X le_rfl (Nat.le_succ _))
        (at_here c X (Nat.le_succ _) le_rfl)
    have h₁ : Cover (coords true (shear g)) (padding d) (lineAt g c X i)
        (u+3*(F (i+1)-F i)) (z+1) S := by
      apply hs.change_start
      · linarith only [hx]
      simp [lineAt,add_comm]
    have h₂ := Panels.sweep (W := thick d (Panels.segment c X i (i+1))) h₁
      (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (sub_nonneg.mpr (hm (Nat.le_succ _))))
      (fun _ hp => h.shear_near (Nat.le_succ _) hi le_rfl hp)
    have h₃ := ih (by omega) h₂
    unfold cells at *
    rw [thick_join (Nat.zero_le i) (Nat.le_succ _),Finset.union_assoc,Nat.cast_succ]
    exact cover_mono h₃ (by linarith) (by linarith)

theorem Flat.cover (h : Flat g c X N E) (hs : |space c (siteAt c X 0)| ≤ 4) (d : ℕ) :
    Cover (coords true (shear g)) (padding d) 0 (4+15*E) N (cells c X N d) := by
  obtain ⟨F,hm,h₀,h₁,h⟩ := h
  have hc := Bound.cover h hm le_rfl (d := d)
    (Cover.empty _ (le_refl (0:ℝ)) (le_refl (0:ℝ)))
  rw [Finset.union_empty] at hc
  apply hc.change_start
  · simp only [lineAt,axis,time_at,Nat.cast_zero,mul_zero,sub_zero,Prod.fst_zero]
    linarith only [hs,h₁,h₀]
  simp [lineAt]

theorem Bound.peak (h : Bound g c X N F) (hi : i < N) :
    (Panels.peak c X i:ℝ) ≤ 3*(F (i+1)-F i)+4 := by
  obtain ⟨p,hp,hq⟩ := peak_spec c X i
  obtain ⟨v,hv,rfl⟩ := cell_site hp
  have hs := h.axis_le (Nat.le_succ _) hi (at_here c X le_rfl (Nat.le_succ _)) hv
  have h₁ := here_bounds hv
  rw [Nat.cast_succ] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁.1 g.speed_pos.le
  have h₃ := mul_le_mul_of_nonneg_left h₁.2 g.speed_pos.le
  have hx : (atRow c X i:ℝ) ≤ space c (siteAt c X i) ∧
      space c (siteAt c X i) < atRow c X i + (1:ℝ) := space_bounds c (siteAt c X i)
  rw [hq,abs_cast,Int.cast_sub]
  change |(c.column v:ℝ)-atRow c X i| ≤ _
  rw [axis,axis,time_at,abs_le] at hs
  rw [abs_le]
  constructor <;> linarith only [hs,hx,h₂,h₃,g.speed_le,space_bounds c v]

theorem Flat.variation (h : Flat g c X N E) : (variation c X N:ℝ) ≤ 3*E+5*N := by
  obtain ⟨F,hm,h₀,h₁,h⟩ := h
  have hv := Finset.sum_le_sum (s := Finset.range N) fun i hi =>
    Bound.peak h (Finset.mem_range.mp hi)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_sub,Finset.sum_const,
    nsmul_eq_mul,Finset.card_range] at hv
  rw [variation_eq,Nat.cast_add,Nat.cast_sum]
  linarith only [h₀,h₁,hv]

theorem Flat.tour (h : Flat g c X N E) (he : E ≤ N)
    (hs : |space c (siteAt c X 0)| ≤ 4) (hn : 5 ≤ N) (d : ℕ) :
    Lattice.Tour 0 (tourFactor d*8*N) (cells c X N d) := by
  have hb : (atRow c X 0).natAbs ≤ N := by
    have hx : (atRow c X 0:ℝ) ≤ space c (siteAt c X 0) ∧
        space c (siteAt c X 0) < atRow c X 0 + (1:ℝ) := space_bounds c (siteAt c X 0)
    have h₁ : (5:ℝ) ≤ N := by exact_mod_cast hn
    apply abs_cast_iff.mp
    rw [abs_le]
    constructor <;> linarith only [h₁,hx,abs_le.mp hs]
  apply (path_tour hb (by omega) d).mono
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by exact_mod_cast
    (show (Panels.variation c X N:ℝ) ≤ 8*N by linarith only [h.variation,he]))

end
end KPZ.Sharp
