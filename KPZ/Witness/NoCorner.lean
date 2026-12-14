module

public import KPZ.Witness.Cheap
public import KPZ.StripBounds

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

variable {b K p : ℝ}

theorem eventual_exclusion (hb : |b| < 1) (hj : slopePlus b < slopeMinus b)
    (hK : 100*(1 + |slopeMinus b| + |slopePlus b|) ≤ K)
    (hp : 0 ≤ p) (hs : 196^16*(2*p) < 1) :
    ∀ᶠ s : ℕ in atTop, ∀ L, FirstRare b K p s L →
      (∀ m : ℝ, m = slopePlus b ∨ m = slopeMinus b →
        ∀ᶠ B : Box in atTop, (grid 1 (3*L)).real {ω |
          FreeFast 0 b (6*s) m (eta b/2*s) (slices ω B)} ≤ p/2) → False := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_fine hj hK)]
    with s he L hL hf
  let G : Grid := ⟨b,s,L,1,hb,he.1,hL.1,zero_lt_one⟩
  apply Grid.no_fine_scale (he.2 G rfl rfl) hp hs
  · change ∀ᶠ B : Box in atTop, (grid 1 L).real {ω | RareTest b K s (slices ω B)} ≤ p
    filter_upwards [eventually_covers 0 b (8*s) L] with B hB
    rw [← crossingChance_eq hB]
    exact hL.2.1
  · intro m hm
    rw [show eta b * (s:ℝ)/2 = eta b/2*s by ring]
    exact hf m hm

theorem no_corner (hb : |b| < 1)
    (hK : 100*(1 + |slopeMinus b| + |slopePlus b|) ≤ K)
    (hp : 0 < p) (hs : 196^16*(2*p) < 1)
    (hf : ∀ ε q : ℝ, 0 < ε → 0 < q → ∃ᶠ s : ℕ in atTop, ∃ L, FirstRare b K p s L ∧
      ∀ m : ℝ, m = slopePlus b ∨ m = slopeMinus b →
        ∀ᶠ B : Box in atTop, (grid 1 (3*L)).real {ω |
          FreeFast 0 b (6*s) m (ε*s) (slices ω B)} ≤ q) : slopePlus b = slopeMinus b := by
  apply (slope_order hb).eq_or_lt.resolve_right
  intro hj
  have h := hf (eta b/2) (p/2) (half_pos (eta_pos hj)) (half_pos hp)
  obtain ⟨s,⟨L,hL,hf⟩,he⟩ := (h.and_eventually (eventual_exclusion hb hj hK hp.le hs)).exists
  exact he L hL hf

end
end KPZ.Witness
