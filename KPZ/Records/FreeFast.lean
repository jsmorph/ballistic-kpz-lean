module

public import KPZ.Records.CoarseProbability
public import KPZ.Records.Extension
public import KPZ.Witness.NoCorner

@[expose] public section

namespace KPZ.Records

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open scoped Witness

variable {b K p R m ε q : ℝ}

theorem cover_estimate (hmesh : MeshEstimate b K p) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → ∀ᶠ J : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∀ k₀ L, Ready b K p k₀ k L → ∀ c : ℝ, ∀ᶠ B : Box in atTop,
        (grid 1 (5*L)).real {ω | ¬ MeshCover c b R C k L J (slices ω B)} ≤ q := by
  obtain ⟨C,hC,h⟩ := hmesh
  refine ⟨C,hC,?_⟩
  intro q hq
  let S := band 0 (R+1)
  have hh : 0 < (S.card:ℝ) := by
    have hn : S.Nonempty := ⟨0,by simp [S]; linarith⟩
    exact_mod_cast Finset.card_pos.mpr hn
  filter_upwards [h _ (div_pos hq hh)] with J hJ
  filter_upwards [hJ] with k hk k₀ L hl c
  have hu := (eventually_all_finset S).mpr fun z _ => hk k₀ L hl (c+z*2^k)
  filter_upwards [hu] with B hb
  let F := fun z : ℤ => {ω : Fin (5*L) → Slice | ¬ MeshGood (c+z*2^k) b C k L J (slices ω B)}
  have he : {ω | ¬ MeshCover c b R C k L J (slices ω B)} ⊆ ⋃ z ∈ S, F z := by
    intro ω hw
    by_contra hn
    exact hw fun z hz => Classical.byContradiction fun h₀ => hn (Set.mem_iUnion.mpr
      ⟨z,Set.mem_iUnion.mpr ⟨hz,h₀⟩⟩)
  apply (measureReal_mono he (measure_ne_top _ _)).trans
  refine (measureReal_biUnion_finset_le _ F).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ q hh.ne']

theorem free_small (hR : 0 < R) (hb : |b| < 1) (hmesh : MeshEstimate b K p)
    (hf : FastStrip b m) (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ k : ℕ in atTop, ∀ k₀ L, Ready b K p k₀ k L → ∀ a : ℝ, ∀ᶠ B : Box in atTop,
      (grid 1 (3*L)).real {ω | FreeFast a b (R*2^k) m (ε*2^k) (slices ω B)} ≤ q := by
  obtain ⟨C,hC,hprob⟩ := cover_estimate hmesh hR
  obtain ⟨J,hJ,he⟩ := ((hprob _ (half_pos hq)).and (extension (K := K) (p := p) (R := R)
    m hb hC.le hε)).exists
  filter_upwards [hJ,he,coarse_small (K := K) (p := p) hR hf hε (half_pos hq) J]
    with k hm he hc k₀ L h a
  let c := a-b*L
  filter_upwards [hm k₀ L h c,hc k₀ L h c] with B hB hB'
  apply le_trans (grid_chunk (show L+3*L ≤ 5*L by omega)
    {rs | FreeFast a b (R*2^k) m (ε*2^k) rs} B).ge
  apply le_trans _ ((measureReal_union_le _ _).trans
    ((add_le_add hB hB').trans (add_halves q).le))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  by_cases hg : MeshCover c b R C k L J (slices ω B)
  · right
    apply he k₀ L h c _ (slices_length ω B) hg
    rw [show c+b*L = a by unfold c; ring]
    exact hω
  exact Or.inl hg

theorem free_records (hb : |b| < 1) (hK : 100 ≤ K) (hp : 0 < p) (hp' : p < 1)
    (hmesh : MeshEstimate b K p) (hf : FastStrip b (slopePlus b)) (hg : FastStrip b (slopeMinus b))
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ᶠ s : ℕ in atTop, ∃ L, FirstRare b K p s L ∧
      ∀ m : ℝ, m = slopePlus b ∨ m = slopeMinus b →
        ∀ᶠ B : Box in atTop, (grid 1 (3*L)).real {ω |
          FreeFast 0 b (6*s) m (ε*s) (slices ω B)} ≤ q := by
  obtain ⟨k₀,hk⟩ := ready_records hb hK hp hp' hf
  have h₆ : (0:ℝ) < 6 := by norm_num
  have hs := (free_small h₆ hb hmesh hf hε hq).and (free_small h₆ hb hmesh hg hε hq)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  refine frequently_atTop.mpr fun a => ?_
  obtain ⟨k,⟨L,hf',hL⟩,⟨h₁,h₂⟩,ha⟩ := (hk.and_eventually
    (hs.and (ht.eventually (eventually_ge_atTop a)))).exists
  refine ⟨2^k,ha,L,hf',?_⟩
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rintro m (rfl|rfl)
  · exact h₁ k₀ L hL 0
  · exact h₂ k₀ L hL 0

theorem no_corner (hb : |b| < 1)
    (hK : 100*(1 + |slopeMinus b| + |slopePlus b|) ≤ K)
    (hp : 0 < p) (hs : 196^16*(2*p) < 1)
    (hmesh : MeshEstimate b K p) (hf : FastStrip b (slopePlus b)) (hg : FastStrip b (slopeMinus b)) :
    slopePlus b = slopeMinus b := by
  have hK' : 100 ≤ K := by linarith [abs_nonneg (slopeMinus b),abs_nonneg (slopePlus b)]
  have hp' : p < 1 := by linarith
  exact Witness.no_corner hb hK hp hs fun _ _ => free_records hb hK' hp hp' hmesh hf hg

end
end KPZ.Records
