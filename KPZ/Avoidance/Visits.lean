module

public import KPZ.Avoidance.History

@[expose] public section

namespace KPZ.Avoidance

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Comparison.Shape Intervals Comparison.Endpoint Comparison.Motion Fields HeightMoments

variable {t : ℝ≥0} {a d e f : ℝ} {x y i j k : ℤ} {ρ : Timeline} {D : Box} {w : List Move}

/-- The closure includes positions on either side of a decision. -/
def Visit (t : ℝ≥0) (ρ : Timeline) (D : Box) (w : List Move) (a : ℝ) (j : ℤ) :=
  a ∈ closure {e ∈ cuts t | Prefix ρ D w e j}

theorem visits (h : Histories t ρ) (hp : Path (ρ (0,t) D) 0 w)
    (ha : a ∈ Set.Icc 0 (t:ℝ)) :
    ∃ j, Visit t ρ D w a j := by
  let F := fun j : window 0 w.length => {e ∈ cuts t | Prefix ρ D w e j}
  have he : cuts t ⊆ ⋃ j, F j := by
    intro e he
    have hh := hp
    rw [h.order.append he (cut_end _) (cuts_sub _ he).2] at hh
    obtain ⟨u,v,hw,hu,_⟩ := hh.split
    have hx : endpoint 0 u ∈ window 0 w.length := by
      rw [mem_window,hw,List.length_append]
      have := decision_bound 0 u
      omega
    exact Set.mem_iUnion.mpr ⟨⟨_,hx⟩,he,u,v,hw,hu,rfl⟩
  have hc : a ∈ closure (cuts t) := by
    rcases ha.2.eq_or_lt with he|he
    · exact subset_closure (he.symm ▸ cut_end t)
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨b,hb,hab,hb'⟩ := cut_between ha.1
      (lt_min he (lt_add_of_pos_right _ hε)) (min_le_left _ _)
    refine ⟨b,hb,?_⟩
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hab)]
    linarith [(lt_min_iff.mp hb').2]
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ((closure_iUnion_of_finite F) ▸
    (closure_mono he hc) : a ∈ ⋃ j, closure (F j))
  exact ⟨j,hj⟩

def Slow (t : ℝ≥0) (v q L : ℝ) (ρ : Timeline) :=
  ∀ (D : Box) (w : List Move) (i : ℤ), Path (ρ (0,t) D) 0 w → endpoint 0 w = i →
    passageScore 0 i (ρ (0,t)) = ↑(score w) → |(i:ℝ)| ≤ v*t →
      ∀ (a d : ℝ) (j k : ℤ), Visit t ρ D w a j → Visit t ρ D w d k →
        L ≤ d-a → |(k:ℝ)-j| ≤ q*(d-a)

theorem slow {v q L M : ℝ} (h : Histories t ρ) (hq : 0 < q) (hL : 0 < L) (hM : L < M)
    (hs : Avoids (cuts t) t v q L ρ) : Slow t v q M ρ := by
  intro D w i hp hi hw hx a d j k hj hk ht
  by_contra! bad
  let ε := min ((d-a-L)/3) ((|(k:ℝ)-j|-q*(d-a))/(3*q))
  have he : 0 < ε :=
    lt_min (by linarith) (div_pos (sub_pos.mpr bad) (by positivity))
  obtain ⟨e,⟨he',he''⟩,ha⟩ := Metric.mem_closure_iff.mp hj ε he
  obtain ⟨f,⟨hf',hf''⟩,hd⟩ := Metric.mem_closure_iff.mp hk ε he
  rw [Real.dist_eq,abs_lt] at ha hd
  have hl : L ≤ f-e := by
    linarith only [ha.1,hd.2,show ε ≤ (d-a-L)/3 from min_le_left _ _,he]
  have hu := hs hx (h.portion he' hf' (by linarith) hp hi hw he'' hf'') hl
  have hv := (le_div_iff₀ (by positivity : 0 < 3*q)).mp
    (show ε ≤ (|(k:ℝ)-j|-q*(d-a))/(3*q) from min_le_right _ _)
  linarith only [hu,hv,mul_lt_mul_of_pos_left (show f-e < d-a+3*ε by linarith) hq]

end
end KPZ.Avoidance
