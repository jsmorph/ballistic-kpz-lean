module

public import KPZ.HeightMoments.Words

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Set

variable {t : ℝ≥0} {ξ : Timeline} {D : Box} {p : List ℕ}

def pathCosts (t : ℝ≥0) (ξ : Timeline) :=
  {r | ∃ D p, Returns t ξ D p ∧ r = sSup (portions (cuts t) (ledger ξ D p))}

theorem same_portions {f g : ℝ → ℝ} (h : EqOn f g (cuts t)) :
    portions (cuts t) f = portions (cuts t) g := by
  ext z
  constructor <;> rintro ⟨a,ha,b,hb,hab,rfl⟩ <;>
    exact ⟨a,ha,b,hb,hab,by rw [h ha,h hb]⟩

theorem Ordered.finite_costs (h : Ordered t ξ) : (pathCosts t ξ).Finite := by
  let V := fun w : List Move =>
    {r | ∃ D p, Returns t ξ D p ∧ Reads (ξ (0,t) D) 0 0 p w ∧
      r = sSup (portions (cuts t) (ledger ξ D p))}
  have hf (w : List Move) : (V w).Subsingleton := by
    rintro _ ⟨D,p,hp,hw,rfl⟩ _ ⟨A,q,hq,hw',rfl⟩
    exact congrArg sSup (same_portions (hp.agree h hw hq hw'))
  apply (h.finite_words.biUnion (t := V) (fun w _ => (hf w).finite)).subset
  rintro _ ⟨D,p,hp,rfl⟩
  obtain ⟨w,hw⟩ := hp.2.reads
  exact mem_iUnion₂.mpr ⟨w,hp.segment h hw,D,p,hp,hw,rfl⟩

theorem Ordered.lub (h : Ordered t ξ) (D : Box) (p : List ℕ) :
    IsLUB (portions (cuts t) (ledger ξ D p))
      (sSup (portions (cuts t) (ledger ξ D p))) :=
  isLUB_csSup ⟨_,0,cut_zero _,0,cut_zero _,le_rfl,rfl⟩
    ⟨_,under_iff.mp (portions_bounded (h.monotone D p))⟩

theorem Ordered.minimum (h : Ordered t ξ) : IsLeast (pathCosts t ξ) (Z t ξ) := by
  obtain ⟨_,D,p,hp,_⟩ := feasible_exists t ξ
  have hn : (pathCosts t ξ).Nonempty := ⟨_,D,p,hp,rfl⟩
  have hf := h.finite_costs
  obtain ⟨r,hr,hmin⟩ := hf.toFinset.exists_min_image id (by
    obtain ⟨z,hz⟩ := hn
    exact ⟨z,hf.mem_toFinset.mpr hz⟩)
  have hr' := hf.mem_toFinset.mp hr
  have hm : r ∈ lowerBounds (pathCosts t ξ) :=
    fun _ hz => hmin _ (hf.mem_toFinset.mpr hz)
  have he : Z t ξ = r := by
    refine IsLeast.csInf_eq ⟨?_,?_⟩
    · obtain ⟨A,q,hq,rfl⟩ := hr'
      exact ⟨A,q,hq,under_iff.mpr (h.lub A q).1⟩
    rintro z ⟨A,q,hq,hz⟩
    exact le_trans (hm ⟨A,q,hq,rfl⟩) ((h.lub A q).2 (under_iff.mp hz))
  rw [he]
  exact ⟨hr',hm⟩

theorem Ordered.scores (h : Ordered t ξ) :
    ∃ D p, Returns t ξ D p ∧
      (∀ g, Extension t (ledger ξ D p) g →
        Z t ξ = sSup (portions (Icc 0 (t:ℝ)) g)) ∧
      Z t ξ = sSup (boundaryCosts t (ledger ξ D p)) := by
  obtain ⟨D,p,hp,he⟩ := h.minimum.1
  exact ⟨D,p,hp,fun _ hg => he.trans hg.suprema.1,
    he.trans (extend_spec (h.monotone D p)).suprema.2⟩

theorem minimum_maximal_cost (t : ℝ≥0) :
    ∀ᵐ ξ ∂process, IsLeast
      {r | ∃ D p, Returns t ξ D p ∧ r = sSup (boundaryCosts t (ledger ξ D p))} (Z t ξ) := by
  filter_upwards [ordered t] with ξ h
  obtain ⟨D,p,hp,_,he⟩ := h.scores
  refine ⟨⟨D,p,hp,he⟩,?_⟩
  rintro _ ⟨A,q,hq,rfl⟩
  exact h.minimum.2 ⟨A,q,hq,(extend_spec (h.monotone A q)).suprema.2.symm⟩

end
end KPZ.HeightMoments
