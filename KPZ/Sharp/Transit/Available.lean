module

public import KPZ.Sharp.Transit.Detour

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

theorem available (g : Grid) : Choice.Available g costBound slopeCost := by
  intro δ hδ
  obtain ⟨H,hh,ht⟩ := threshold g hδ
  refine ⟨replacementBound H, by unfold replacementBound costBound; positivity, H,hh,?_⟩
  intro c hg u
  refine ⟨primary hg u,?_⟩
  intro A B ha hb hm
  have ha' := hh.le.trans ha
  have he := estimate_upper ha' hb c u
  exact ⟨{
    X := estimate c u A B
    low := estimate_low ha' hb c u
    regular := he.toRegular
    mean := he.bound
    usual := fun ω hω => estimate_usual hg u ω B hω
    fail := failed hg u A B H
    measurable := failed_measurable hg ha' hb hm u H
    localized := failed_uses hg u A B H
    rare := failed_prob hg ha' hb hm u hh ht
    W := replacement c u H
    nonneg := replacement_nonneg c u hh.le
    small := replacement_small c u hh.le
    independent := replacement_independent c u H
    detour := fun _ h => detour hg ha h }⟩

end
end KPZ.Sharp.Transit
