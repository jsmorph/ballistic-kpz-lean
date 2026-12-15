module

public import KPZ.Landscape

@[expose] public section

namespace KPZ.TimeDelay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Calibration Fields Comparison.Endpoint Profiles Intrinsic KPZDirectedLandscape Geodesics Drift

variable {C A r x y : ℝ} {Q : FieldLaw}

def InWindow (A E : ℝ) (F : Passage) :=
  ∀ x ∈ Icc (-A) A, ∀ y ∈ Icc (-A) A,
    |fieldAt F 0 1 zero_lt_one x y + (y-x)^2| < 1/2*(y-x)^2 + E

theorem window_open (A E : ℝ) : IsOpen {F | InWindow A E F} := by
  let G := {w : Passage × ℝ × ℝ |
    |fieldAt w.1 0 1 zero_lt_one w.2.1 w.2.2 + (w.2.2-w.2.1)^2| <
      1/2*(w.2.2-w.2.1)^2 + E}
  have ho : IsOpen G := by
    unfold G fieldAt
    exact isOpen_lt (by fun_prop) (by fun_prop)
  let K := Icc (-A) A ×ˢ Icc (-A) A
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  apply isOpen_iff_mem_nhds.mpr
  intro F hF
  have he : ({F} : Set Passage) ×ˢ K ⊆ G := by
    rintro ⟨F',x,y⟩ ⟨(rfl : F' = F),hx,hy⟩
    exact hF x hx y hy
  obtain ⟨V,W,hV,_,hv,hw,h⟩ := generalized_tube_lemma isCompact_singleton hk ho he
  exact Filter.mem_of_superset (hV.mem_nhds (hv (mem_singleton F))) fun H hH x hx y hy =>
    h (show (H,x,y) ∈ V ×ˢ W from ⟨hH,hw ⟨hx,hy⟩⟩)

theorem window_sample (Q : FieldLaw) {P : ℕ → FieldLaw} (hp : Tendsto P atTop (𝓝 Q))
    {E c d : ℝ} (hc : 0 ≤ c) (hd : c < d)
    (he : Except (Q : Measure Passage) c (InWindow A E)) :
    ∀ᶠ n : ℕ in atTop, Except (P n : Measure Passage) d (InWindow A E) := by
  let F := {F | InWindow A E F}ᶜ
  have hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hp (window_open A E).isClosed_compl
  have hl : (Q : Measure Passage) F ≤ ENNReal.ofReal c :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mpr he
  have ht := hu.trans_lt (hl.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt hd)).mpr hd))
  filter_upwards [eventually_lt_of_limsup_lt ht] with n hn
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hc.trans hd.le)).mp hn.le

end
end KPZ.TimeDelay
