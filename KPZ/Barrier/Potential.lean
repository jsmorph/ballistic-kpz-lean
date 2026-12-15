module

public import KPZ.Barrier.Shape

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {n i j k L : ℕ} {ω : Sample n} {Z : Zone} {P : Track}
  {S : Box} {U : Set ℤ} {x y : ℤ} {a b r e c : ℝ}

def entry (S : Box) (c : ℝ) (x : ℤ) : ℝ :=
  if h : S.Nonempty then S.inf' h (fun y => c*dist y x) else 0

theorem entry_le (hx : x ∈ S) (c : ℝ) (y : ℤ) : entry S c y ≤ c*dist x y := by
  rw [entry,dite_eq_left ⟨x,hx⟩]
  exact Finset.inf'_le _ hx

theorem entry_at (hS : S.Nonempty) (c : ℝ) (x : ℤ) :
    ∃ z ∈ S, entry S c x = c*dist z x := by
  rw [entry,dite_eq_left hS]
  exact Finset.exists_mem_eq_inf' _ _

theorem entry_nonneg (hc : 0 < c) (S : Box) (x : ℤ) : 0 ≤ entry S c x := by
  by_cases h : S.Nonempty
  · obtain ⟨z,_,hz⟩ := entry_at h c x
    rw [hz]
    exact mul_nonneg hc.le (dist_nonneg _ _)
  rw [entry,dite_eq_right h]

theorem entry_source (c : ℝ) (x : ℤ) (hx : x ∈ S) : entry S c x ≤ 0 := by
  simpa [dist_self] using entry_le hx c x

theorem entry_near (hS : S.Nonempty) (hc : 0 < c) (x y : ℤ) :
    entry S c y ≤ entry S c x + c*dist x y := by
  obtain ⟨z,hz,he⟩ := entry_at hS c x
  rw [he,← mul_add]
  exact (entry_le hz _ _).trans (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hc.le)

structure Bounds (Z : Zone) (L : ℕ) (e c b r : ℝ) : Prop where
  error : 0 < e
  price : 0 < c
  cheap : c ≤ 1
  radius : 12*Z.radius ≤ e
  length : e ≤ L
  level : b ≤ c*L/4
  cost : (speed+6)*e ≤ r/2

private theorem restart (h : Uniform Z L e c ω) (hb : Bounds Z L e c b r)
    (hS : S.Nonempty) (hj : j ≤ n) (hL : j ≤ L)
    (hp : Walk Z ω 0 j P) (hl : Low P 0 j (a-entry S c (P.site 0)))
    (hfar : span 0 j < e ∨ span 0 j/4 < dist (P.site 0) (P.site j))
    (hy : y ∈ Z.domain) (hd : dist (P.site j) y ≤ 3*Z.radius) :
    Reach Z ω (entry S c) j y (a+r/2) := by
  have h₀ := h 0 j (by omega) hj (by omega)
  have h₁ := entry_near hS hb.price (P.site 0) y
  have h₂ := mul_le_mul_of_nonneg_left (dist_triangle (P.site 0) (P.site j) y) hb.price.le
  have h₃ : c*dist (P.site j) y ≤ e :=
    (mul_le_of_le_one_left (dist_nonneg _ _) hb.cheap).trans
      (by linarith [hb.radius,Z.nonneg])
  have h₄ : entry S c y ≤ a+2*e := by
    rcases lt_or_ge (span 0 j) e with ht|ht
    · linarith only [h₀.short _ hp ht,h₁,h₂,h₃,hl.nonneg (Nat.zero_le j)]
    have he := h₀.far _ hp ht (hfar.resolve_left ht.not_gt)
    unfold charge at he
    linarith only [he,h₁,h₂,h₃,hl 0 j le_rfl (by omega) le_rfl,hb.error,
      mul_pos hb.price (hb.error.trans_le ht)]
  obtain ⟨Q,hq,hq₀,hq₁,hq'⟩ := h.vertical hb.error hy (Nat.zero_le j) hj (by omega)
  refine ⟨Q,hq,hq₁,hq'.mono ?_⟩
  rw [hq₀]
  linarith [hb.cost,hb.error]

theorem Uniform.nearby (h : Uniform Z L e c ω) (hb : Bounds Z L e c b r)
    (hS : S.Nonempty) : Nearby Z (entry S c) b r ω := by
  rintro j hj x y hy hd a ha ⟨P,hp,rfl,hl⟩
  let i := j-L
  have hij : i ≤ j := Nat.sub_le _ _
  have hL : j ≤ i+L := by unfold i; omega
  by_cases hm : e ≤ span i j ∧ dist (P.site i) (P.site j) ≤ span i j/4
  · obtain ⟨Q,hq,hq₀,hq₁,hq'⟩ := h.repair hb.error hb.radius hij hj hL hm.1 hp hl hm.2 hy hd
    refine ⟨Q,hq,hq₁,hq'.mono ?_⟩
    rw [hq₀]
    linarith [hb.cost,hb.error]
  have hlt : j < L := by
    by_contra! ht
    have he : span i j = L := by
      unfold span i
      rw [Nat.cast_sub ht]
      ring
    have ht' := hb.length.trans_eq he.symm
    apply hm
    refine ⟨ht',(h i j hij hj hL).central hb.price hb.error ht' (hp.sub (by omega) le_rfl) ?_⟩
    rw [he]
    unfold charge
    linarith only [hl i j (by omega) hij le_rfl,hb.level,ha,entry_nonneg hb.price S (P.site 0)]
  rw [show i = 0 by unfold i; omega] at hm
  apply restart h hb hS hj hlt.le hp hl _ hy hd
  exact (not_and_or.mp hm).imp lt_of_not_ge lt_of_not_ge


theorem Uniform.return_source (h : Uniform Z L e c ω) (hb : Bounds Z L e c b r)
    (hS : S.Nonempty) (hs : S ⊆ Z.domain) (hn : L ≤ n)
    (hx : x ∈ U) (hh : Reach Z ω (entry S c) n x b) :
    Success Z ω S U (speed*L+b) := by
  obtain ⟨P,hp,rfl,hl⟩ := hh
  obtain ⟨u,hu,he⟩ := entry_at hS c (P.site 0)
  have h₀ := h 0 L (by omega) hn (by omega)
  have h₁ : span 0 L = (L:ℝ) := by simp [span]
  have h₂ := hb.length.trans_eq h₁.symm
  have h₃ : dist u (P.site 0) ≤ span 0 L/4 := by
    apply le_of_mul_le_mul_left _ hb.price
    rw [h₁]
    linarith only [he,hl.nonneg (Nat.zero_le n),hb.level]
  have hp₀ := entry_nonneg hb.price S (P.site 0)
  have h₄ : dist (P.site 0) (P.site L) ≤ span 0 L/4 := by
    apply h₀.central hb.price hb.error h₂ (hp.sub le_rfl hn)
    rw [h₁,charge]
    linarith only [hp₀,hb.level,hl 0 L le_rfl (Nat.zero_le L) hn]
  obtain ⟨Q,hq,hq₀,hq₁,_⟩ := h₀.upper _ (hs hu) _ (hp.1 _ (Nat.zero_le L) hn) h₂
    (by linarith only [h₃,h₄,dist_triangle u (P.site 0) (P.site L)])
  refine ⟨glue Q P L,hq.glue (hp.sub (Nat.zero_le L) le_rfl) hq₁,?_,?_,?_⟩
  · rwa [site_left _ _ (Nat.zero_le L),hq₀]
  · rwa [site_right hq₁ hn]
  exact (hq.low.glue (hl.sub (Nat.zero_le L) le_rfl) (Nat.zero_le L) hn).mono
    (by rw [Nat.cast_zero,sub_zero]; linarith)

def exceeds (Z : Zone) (S : Box) (U : Set ℤ) (B : ℝ) (ω : Sample n) :=
  B < speed*n ∧ ¬Success Z ω S U B

theorem bound_of_shape {τ : ℝ≥0} (hb : Bounds Z L e c (k*(2*r)) r) (hr : 2*speed ≤ r)
    (hS : S.Nonempty) (hs : S ⊆ Z.domain)
    {p δ : ℝ} (hp : p < 1) (hd : (grid τ n).real {ω | ¬Uniform Z L e c ω} ≤ δ)
    (hf : (grid τ n).real {ω | ¬Success Z ω S U r} ≤ p) :
    (grid τ n).real {ω | exceeds Z S U (speed*L+k*(2*r)) ω} ≤ p^k + δ/(1-p) + δ := by
  rcases le_or_gt L n with hn|hn
  · apply le_trans _ (barrier (G := {ω | Uniform Z L e c ω}) hr (entry_source c)
      (fun _ h => Uniform.nearby h hb hS) hd hf hp
      (fun _ h _ hx => Uniform.return_source h hb hS hs hn hx))
    exact measureReal_mono (fun _ h => h.2) (measure_ne_top _ _)
  have hδ := measureReal_nonneg.trans hd
  have hp₀ := measureReal_nonneg.trans hf
  have hr₀ : 0 ≤ 2*r := by linarith [speed_pos]
  have he : {ω : Sample n | exceeds Z S U (speed*L+k*(2*r)) ω} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ω ⟨h,_⟩
    exact h.not_ge ((mul_le_mul_of_nonneg_left (by exact_mod_cast hn.le) speed_pos.le).trans
      (le_add_of_nonneg_right (by positivity)))
  rw [he,measureReal_empty]
  have hp₁ := sub_pos.mpr hp
  positivity

end
end KPZ.Barrier
