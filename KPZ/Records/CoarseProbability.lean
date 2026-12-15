module

public import KPZ.Records.Coarse
public import KPZ.StripTrials

@[expose] public section

namespace KPZ.Records

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open scoped Witness

variable {R b K p c m ε q : ℝ} {k₀ k L H i n : ℕ}

theorem grid_chunk (h : i+n ≤ H) (A : Set (List History)) (B : Box) :
    (grid 1 H).real {ω | ((slices ω B).drop i).take n ∈ A} =
      (grid 1 n).real {ω | slices ω B ∈ A} := by
  simp_rw [← slices_part h]
  exact (part_grid 1 h).measureReal_preimage
    ((MeasurableSet.of_discrete (s := A)).preimage (grid_slices 1 n B).measurable).nullMeasurableSet

theorem fast_translate (c b R p u : ℝ) (k n : ℕ) :
    ∀ᶠ B : Box in atTop, (grid 1 n).real {ω | Fast c b ((R+10)*2^k) p u (slices ω B)} ≤
      stripProb 1 n 0 b ((R+11)*2^k) (fastSet 0 b ((R+11)*2^k) p u n) := by
  filter_upwards [eventually_covers ⌊c⌋ b ((R+11)*2^k) n] with B hB
  rw [← stripProb_shift _ _ ⌊c⌋,stripProb_fast _ hB]
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨x,y,l,hk,he⟩
  refine ⟨x,y,l,hk.widen ?_,he⟩
  intro i _
  rw [add_sub_add_right_eq_sub,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le c))]
  linarith [Int.lt_floor_add_one c,one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := k)]

theorem coarse_test_small (hR : 0 < R) (hf : FastStrip b m) (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, L ≤ (2^k)^3 → ∀ c : ℝ, ∀ i n : ℕ, 0 < n → i+n ≤ 5*L →
      ∀ᶠ B : Box in atTop, (grid 1 (5*L)).real {ω | coarseTest c b R m ε k i n (slices ω B)} ≤ q := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hs := hf (R+11) 5 (ε/2) q (by positivity) (by norm_num) (half_pos hε) hq
  filter_upwards [ht.eventually hs] with k hk L hL c i n hn hi
  have hl : n ≤ 5*(2^k)^3 := (Nat.le_add_left _ _).trans (hi.trans (Nat.mul_le_mul_left _ hL))
  have hh := hk n hn (by exact_mod_cast hl) 1 (by norm_num) le_rfl
  simp only [NNReal.coe_one,mul_one,Nat.cast_pow,Nat.cast_ofNat,div_mul_eq_mul_div] at hh
  let u := (profile b-m*b)*n + ε*2^k/2
  filter_upwards [fast_translate (c+b*i) b R (-m) u k n] with B hB
  rw [show (grid 1 (5*L)).real {ω | coarseTest c b R m ε k i n (slices ω B)} = _
    from grid_chunk hi {rs | Fast (c+b*i) b ((R+10)*2^k) (-m) u rs} B]
  exact hB.trans hh.le

theorem coarse_small (hR : 0 < R) (hf : FastStrip b m) (hε : 0 < ε) (hq : 0 < q) (J : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ k₀ L, Ready b K p k₀ k L → ∀ c : ℝ, ∀ᶠ B : Box in atTop,
      (grid 1 (5*L)).real {ω | CoarseFast c b R m ε k L J (slices ω B)} ≤ q := by
  have hcount : 0 < (count J:ℝ) := by unfold count; positivity
  let δ := q / (count J:ℝ)^2
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [coarse_test_small hR hf hε hδ,eventually_last J] with k hk hJ k₀ L h c
  have hi : ∀ᶠ B : Box in atTop, ∀ a ∈ pairs L J, (grid 1 (5*L)).real
      {ω | coarseTest c b R m ε k a.1 a.2 (slices ω B)} ≤ δ := by
    apply (eventually_all_finset _).mpr
    intro a ha
    have he := (Finset.mem_filter.mp ha).2
    exact hk L h.cubic c a.1 a.2 he.1 he.2
  filter_upwards [hi] with B hB
  let F := fun a : ℕ × ℕ => {ω : Fin (5*L) → Slice |
    coarseTest c b R m ε k a.1 a.2 (slices ω B)}
  have he : {ω : Fin (5*L) → Slice | CoarseFast c b R m ε k L J (slices ω B)} ⊆
      ⋃ a ∈ pairs L J, F a := by
    rintro ω ⟨i,n,hi,hn,hp,ht,hf⟩
    exact Set.mem_iUnion.mpr ⟨(i,n),Set.mem_iUnion.mpr
      ⟨h.mem_pairs (hJ L h.linear) hi hn hp ht,hf⟩⟩
  apply (measureReal_mono he (measure_ne_top _ _)).trans
  refine (measureReal_biUnion_finset_le _ F).trans ((Finset.sum_le_sum hB).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : ((pairs L J).card : ℝ) ≤ (count J:ℝ)^2 := by exact_mod_cast card_pairs L J
  exact (mul_le_mul_of_nonneg_right hc hδ.le).trans (mul_div_cancel₀ _ (by positivity)).le

end
end KPZ.Records
