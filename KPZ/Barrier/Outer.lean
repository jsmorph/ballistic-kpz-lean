module

public import KPZ.Barrier.Strip

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

variable {n : ℕ} {ω : Sample n} {S : Box} {U : Set ℤ} {P : Track} {D : Box} {r : ℝ}

def outer (n : ℕ) := band 0 (21*(n:ℝ)^2)

def Bounded (ω : Sample n) :=
  ∀ i : Fin n, ∀ x ∈ outer n, Decision (10*(1+(n:ℝ))) x (ω i)

theorem outer_card (hn : 10 ≤ n) : (outer n).card ≤ n^4 := by
  have hn' : 10 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₂ : 100 ≤ (n:ℝ)^2 := by nlinarith
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow]
  exact (card_band 0 (by positivity : 0 ≤ 21*(n:ℝ)^2)).trans
    (by nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (n:ℝ))])

theorem outer_mem {x : ℤ} {i : ℕ} (hi : i ≤ n)
    (hx : |(x:ℝ)| ≤ (n:ℝ)^2+20*n*i) : x ∈ outer n := by
  rw [outer,mem_band,sub_zero]
  linarith only [hx,mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ n by exact_mod_cast hi)
    (Nat.cast_nonneg (α := ℝ) n)]

theorem outer_start (hS : S ⊆ band 0 ((n:ℝ)^2)) : S ⊆ outer n := by
  intro x hx
  have hh := hS hx
  rw [mem_band,sub_zero] at hh
  exact outer_mem (i := 0) (by omega) (by simpa)

theorem Trip.local (h : Trip D (fun i => ω i D) P)
    (hc : Coherent ω) (hd : Bounded ω) (hn : 1 ≤ n)
    (hs : P.site 0 ∈ band 0 ((n:ℝ)^2)) :
    Trip (outer n) (fun i => ω i (outer n)) P := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht (i : ℕ) (hi : i ≤ n) : |(P.site i:ℝ)| ≤ (n:ℝ)^2+20*n*i := by
    induction i with
    | zero => simpa [mem_band] using hs
    | succ i ih =>
      specialize ih (by omega)
      obtain ⟨k,hk,_⟩ := h.2 ⟨i,hi⟩
      have he := (hd _ _ (outer_mem (by omega) ih)).limit hk
      change dist (P.site i) (P.site (i+1)) + k ≤ _ at he
      rw [dist] at he
      rw [Nat.cast_succ]
      linarith only [he,Nat.cast_nonneg (α := ℝ) k,ih,hn',
        abs_sub_abs_le_abs_sub (P.site (i+1):ℝ) (P.site i)]
  refine ⟨fun i hi => outer_mem hi (ht i hi),?_⟩
  intro i
  obtain ⟨k,⟨p,hp,he,hs⟩,hk⟩ := h.2 i
  have hh := ht i i.isLt.le
  have hu := (hd i _ (outer_mem i.isLt.le hh)).length hp
  have hw : window (P.site i) p.length ⊆ outer n := by
    intro z hz
    have hv := window_dist hz
    rw [dist] at hv
    refine outer_mem (i := i+1) i.isLt ?_
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hv,hh,hu,hn',abs_sub_abs_le_abs_sub (z:ℝ) (P.site i)]
  have hl := path_view (hc i) hp hw
  rw [he] at hl
  exact ⟨k,Reversal.leg_mono hl hs,hk⟩

theorem Passage.local (h : Passage ω S U r) (hc : Coherent ω) (hd : Bounded ω)
    (hn : 1 ≤ n) (hs : S ⊆ band 0 ((n:ℝ)^2)) : Crossing (outer n) ω S U r := by
  obtain ⟨D,P,hp,hx,hy,hl⟩ := h
  exact ⟨P,hp.local hc hd hn (hs hx),hx,hy,hl⟩

theorem outer_width (hn : 10 ≤ n) (hr : r ≤ n) :
    ∃ l v : ℤ, outer n = Finset.Icc l v ∧ (l:ℝ)+r ≤ v := by
  have hn' : 10 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨⌈0-21*(n:ℝ)^2⌉,⌊0+21*(n:ℝ)^2⌋,rfl,?_⟩
  nlinarith [Int.ceil_lt_add_one (0-21*(n:ℝ)^2),Int.lt_floor_add_one (0+21*(n:ℝ)^2)]

theorem outer_bound (hn : 10 ≤ n) :
    (grid 1 n).real {ω | ¬Bounded ω} ≤ (n:ℝ)^5 * exp (-(n:ℝ)) := by
  let F (i : Fin n) (x : ℤ) := {ω : Sample n | ¬Decision (10*(1+(n:ℝ))) x (ω i)}
  have hF (i : Fin n) (x : ℤ) : (grid 1 n).real (F i x) ≤ exp (-(n:ℝ)) := by
    have h := (pull_bound (grid_eval 1 i) _).trans (decision_bound_prob 1 n x)
    rw [NNReal.coe_one] at h
    exact h
  have hh (i : Fin n) : (grid 1 n).real (⋃ x ∈ outer n, F i x) ≤
      (n:ℝ)^4 * exp (-(n:ℝ)) := by
    apply (measureReal_biUnion_finset_le _ _).trans
    refine (Finset.sum_le_sum (fun x _ => hF i x)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast outer_card hn) (exp_pos _).le
  apply le_trans (b := (grid 1 n).real (⋃ i, ⋃ x ∈ outer n, F i x))
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hh
    unfold Bounded at hh
    push Not at hh
    simpa only [Set.mem_iUnion,exists_prop,F,Set.mem_ofPred_eq] using hh
  apply (measureReal_iUnion_fintype_le _).trans
  refine (Finset.sum_le_sum (fun i _ => hh i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem outer_likely {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (grid 1 n).real {ω | ¬Bounded ω} ≤ ε := by
  have he := polynomial_decay zero_lt_one zero_lt_one (1/ε) 5 0
  filter_upwards [he,eventually_ge_atTop 10] with n he hn
  rw [pow_zero,div_one,rpow_one,neg_one_mul,mul_assoc] at he
  apply (outer_bound hn).trans
  apply (div_le_one hε).mp
  rw [div_eq_mul_one_div,mul_comm]
  exact he

theorem crossing_prob (hn : 10 ≤ n) (hs : S ⊆ band 0 ((n:ℝ)^2))
    {p q : ℝ} (hp : (grid 1 n).real {ω | ¬Passage ω S U r} ≤ p)
    (hq : (grid 1 n).real {ω | ¬Bounded ω} ≤ q) :
    (grid 1 n).real {ω | ¬Crossing (outer n) ω S U r} ≤ p+q := by
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add hp hq))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [coherent_ae 1 n] with ω hc hh
  by_contra he
  have h₁ : Passage ω S U r := by_contra fun h => he (.inl h)
  have h₂ : Bounded ω := by_contra fun h => he (.inr h)
  exact hh (h₁.local hc h₂ (by omega) hs)

end
end KPZ.Barrier
