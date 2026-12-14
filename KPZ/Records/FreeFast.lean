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

variable {b K p m ε q : ℝ}

theorem free_small (hb : |b| < 1) (hmesh : MeshEstimate b K p)
    (hf : FastStrip b m) (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ k : ℕ in atTop, ∀ k₀ L, Ready b K p k₀ k L → ∀ᶠ B : Box in atTop,
      (grid 1 (3*L)).real {ω | FreeFast 0 b (6*2^k) m (ε*2^k) (slices ω B)} ≤ q := by
  obtain ⟨C,hC,hprob⟩ := hmesh
  obtain ⟨J,hJ,he⟩ := ((hprob _ (half_pos hq)).and (extension (K := K) (p := p)
    m hb hC.le hε)).exists
  filter_upwards [hJ,he,coarse_small (K := K) (p := p) hf hε (half_pos hq) J]
    with k hm he hc k₀ L h
  let c := -(b*L)
  filter_upwards [hm k₀ L h c,hc k₀ L h c] with B hB hB'
  apply le_trans (grid_chunk (show L+3*L ≤ 5*L by omega)
    {rs | FreeFast 0 b (6*2^k) m (ε*2^k) rs} B).ge
  apply le_trans _ ((measureReal_union_le _ _).trans
    ((add_le_add hB hB').trans (add_halves q).le))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  by_cases hg : MeshGood c b C k L J (slices ω B)
  · right
    apply he k₀ L h c _ (slices_length ω B) hg
    rw [show c+b*L = 0 by unfold c; ring]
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
  have hs := (free_small hb hmesh hf hε hq).and (free_small hb hmesh hg hε hq)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  refine frequently_atTop.mpr fun a => ?_
  obtain ⟨k,⟨L,hL⟩,⟨h₁,h₂⟩,ha⟩ := (hk.and_eventually
    (hs.and (ht.eventually (eventually_ge_atTop a)))).exists
  refine ⟨2^k,ha,L,hL.first,?_⟩
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rintro m (rfl|rfl)
  · exact h₁ k₀ L hL
  · exact h₂ k₀ L hL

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
