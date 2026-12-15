module

public import KPZ.Later.Bins
public import KPZ.Slow.Theorem

@[expose] public section

namespace KPZ.Later

open MeasureTheory Set Filter Penalty Road Local Junction
open scoped Classical
noncomputable section

variable {d c : Setup} {i j k t : ℤ} {ω : Inputs} {n m : ℕ}
open Access
variable {H : ℤ} {g T : ℕ}
variable {a b B Q R D : ℕ} {C L s : ℝ}

theorem first_cut (d : Setup) (ht : H*d.f.layers ≤ t) :
    ∃ j : ℤ, falls j = true ∧ 0 ≤ cut d j ∧ cut d j + H*d.f.layers ≤ t ∧
      t ≤ cut d j + (H+8)*d.f.layers := by
  let i := (t-H*d.f.layers)/(8*d.f.layers)
  have h := d.layers
  have hp : 0 < 8*(d.f.layers:ℤ) := by positivity
  have hi : 0 ≤ i := Int.ediv_nonneg (sub_nonneg.mpr ht) hp.le
  have hb := (Int.ediv_eq_iff_of_pos hp).mp (show (t-H*d.f.layers)/(8*d.f.layers) = i by rfl)
  refine ⟨2*i,by simp [falls],?_,?_,?_⟩
  · unfold cut
    positivity
  · unfold cut
    linarith only [hb.1]
  · unfold cut
    linarith only [hb.2]

theorem enclose (h : Compatible c d C) (ht : 0 < T) (hu : (T:ℝ) ≤ s*width c d)
    (hg : 2*(H:ℝ)+9+s*C ≤ 4*g) (ha : (H*d.f.layers).toNat ≤ a) :
    ∃ j : ℤ, falls j = true ∧ 0 ≤ cut d j ∧ cut d j + H*d.f.layers ≤ Panels.layer c (a*T) ∧
      Panels.layer c ((a+block c d T)*T) + H*d.f.layers ≤ cut d (j+g) := by
  have h₀ : H*d.f.layers ≤ Panels.layer c (a*T) := by
    have hu' := (Nat.le_mul_of_pos_right a ht).trans (Nat.le_mul_of_pos_right _ c.layers)
    rw [Panels.layer,← Nat.cast_mul]
    omega
  obtain ⟨j,hj,h₁,h₂,h₃⟩ := first_cut d h₀
  refine ⟨j,hj,h₁,h₂,?_⟩
  have hm := (block_bounds h ht hu).2
  have hm' : 2*(H:ℝ)*d.f.layers + 8*d.f.layers + block c d T * (T:ℝ) * c.f.layers ≤
      4*g*(d.f.layers:ℝ) := by
    linarith only [hm,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg d.f.layers)]
  have hh : 2*H*d.f.layers + 8*d.f.layers + (block c d T:ℤ) * T * c.f.layers ≤
      4*(g:ℤ)*d.f.layers := by exact_mod_cast hm'
  simp only [cut,Panels.layer,Nat.cast_add,Nat.cast_mul] at h₃ ⊢
  linarith only [hh,h₃]

theorem windows (h : Compatible c d C) (hB : 0 < B) (hT : T = b+16*B)
    (hQ : T ≤ Q*B) (hu : (T:ℝ) ≤ s*width c d)
    (hH : 8+((R:ℝ)+1)*s ≤ H) (hH' : 100 < H) (hD : 6*C*Q+1 ≤ D)
    (hg : 2*(H:ℝ)+9+s*C ≤ 4*g) (hg' : g%2 = 1)
    (hL : 2*(D:ℝ)+1 ≤ L^2) (hL' : 32*(g:ℝ)*C ≤ L^2) :
    SlowIntervals.HasWindows c (path d).site T B b R L := by
  have ht : 0 < T := by omega
  have hm := block_pos c d T
  let m := block c d T
  refine ⟨(H*d.f.layers).toNat,m,hm,?_⟩
  intro u
  let a := (H*d.f.layers).toNat + u*m
  obtain ⟨j,hj,hj',hl,hr⟩ := enclose h ht hu hg (a := a) (by unfold a; omega)
  have hk : falls (j+g) = false := by
    simp [falls] at hj ⊢
    omega
  refine ⟨⟨ends d j (j+g),interior d j (j+g) H,sites a B D m (width c d),allowance c d j g,
    fixed d _ _ hH',card a B _ hm hL,fun _ => covers h.wide hT hu hH hl hr,
    allowance_int _ _ _ _,?_,?_⟩⟩
  · exact (allowance_mean h.mesh j g).trans ((mul_le_mul_of_nonneg_left h.cheap
      (show 0 ≤ 32*(g:ℝ) by positivity)).trans hL')
  have hh : 0 ≤ H*d.f.layers := mul_nonneg (by omega) (Int.natCast_nonneg _)
  filter_upwards [routes c hj hk (by omega) hj' H] with ω hω
  refine ⟨hω.1,hω.2.1,fun i hi =>
    ⟨mem_sites h hB hQ hm (block_bounds h ht hu).1 hD ω hi,hω.2.2 i T ?_ ?_⟩⟩
  · apply le_trans _ ((Panels.layer_mono c).monotone (Nat.mul_le_mul_right T (Finset.mem_Ico.mp hi).1))
    exact (le_add_of_nonneg_right hh).trans hl
  · have he := Nat.succ_le_of_lt (Finset.mem_Ico.mp hi).2
    exact ((Panels.layer_mono c).monotone (Nat.mul_le_mul_right T he)).trans
      ((le_add_of_nonneg_right hh).trans hr)

theorem enclosed {f : Filter ℕ} {A B : ℕ → Setup}
    (h : ∀ᶠ n in f, Compatible (A n) (B n) C) :
    SlowIntervals.Enclosed f A (fun n => (path (B n)).site) (fun n => width (A n) (B n)) := by
  intro R Q s _
  obtain ⟨H,hH⟩ := exists_nat_gt (max 100 (8+((R:ℝ)+1)*s))
  obtain ⟨hH₁,hH₂⟩ := max_lt_iff.mp hH
  obtain ⟨D,hD⟩ := exists_nat_gt (6*C*Q+1)
  obtain ⟨g,hg⟩ := exists_nat_gt (2*(H:ℝ)+9+s*C)
  let l := max (2*(D:ℝ)+1) (32*((2*g+1:ℕ):ℝ)*C)
  have hl : 0 ≤ l := le_trans (by positivity) (le_max_left _ _)
  refine ⟨Real.sqrt l,?_⟩
  filter_upwards [h] with n hn T B t hB hT hQ hu
  apply windows (g := 2*g+1) (D := D) (H := H) hn hB hT hQ hu
  · exact_mod_cast hH₂.le
  · exact_mod_cast hH₁
  · exact hD.le
  · push_cast
    linarith only [hg,Nat.cast_nonneg (α := ℝ) g]
  · omega
  · rw [Real.sq_sqrt hl]
    exact le_max_left _ _
  · rw [Real.sq_sqrt hl]
    exact le_max_right _ _

end
end KPZ.Later
