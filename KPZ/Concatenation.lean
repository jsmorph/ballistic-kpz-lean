module

public import KPZ.Mean

@[expose] public section

namespace KPZ

open MeasureTheory Filter
open scoped NNReal
noncomputable section

theorem continue_path {ω η : Slice} {x : ℤ} {w : List Move} {B : Box}
    (p : Path (ω B) x w) (hω : Consistent ω) (hη : Consistent η)
    (hd : FiniteDepth η (endpoint x w)) (hj : FiniteDepth (join (ω,η)) x) :
    score w + seed (endpoint x w) η ≤ seed x (join (ω,η)) := by
  obtain ⟨A,q,hq,eq⟩ := hd.attained
  obtain ⟨u,pu,eu,su,_⟩ := p.insert (hω.sublist (show B ⊆ B ∪ A from Finset.subset_union_left))
  obtain ⟨v,pv,_,sv,_⟩ := hq.insert (hη.sublist (show A ⊆ B ∪ A from Finset.subset_union_right))
  rw [← eu] at pv
  apply le_trans _ (hj.le_seed (B ∪ A))
  apply le_trans _ (pu.append pv).le_best
  rw [score_append,← eq]
  exact Nat.add_le_add su sv

theorem seed_continue (s t : ℝ≥0) (x : ℤ) :
    ∀ᵐ ω ∂clocks s, ∃ y, ∀ᵐ η ∂clocks t,
      seed x ω + seed y η ≤ seed x (join (ω,η)) := by
  have hj := (join_clocks s t).quasiMeasurePreserving.ae (finite_depth (s+t))
  filter_upwards [clocks_consistent s, finite_depth s, Measure.ae_ae_of_ae_prod hj]
    with ω hω hd hm
  obtain ⟨B,w,p,e⟩ := (hd x).attained
  refine ⟨endpoint x w,?_⟩
  filter_upwards [clocks_consistent t, finite_depth t, hm] with η hη he h
  rw [← e]
  exact continue_path p hω hη (he _) (h x)

theorem mean_superadditive (s t : ℝ≥0) : mean s + mean t ≤ mean (s+t) := by
  let M (ω : Slice) : ℝ := seed 0 ω
  have hM := seed_integrable (s+t) 0
  have hj : Integrable (fun p => M (join p)) ((clocks s).prod (clocks t)) :=
    (join_clocks s t).integrable_comp_of_integrable hM
  calc
    _ = ∫ ω, M ω + mean t ∂clocks s := by
      rw [integral_add (seed_integrable s 0) (integrable_const _),integral_const,
        probReal_univ,one_smul]
      rfl
    _ ≤ ∫ ω, ∫ η, M (join (ω,η)) ∂clocks t ∂clocks s := by
      apply integral_mono_ae ((seed_integrable s 0).add (integrable_const _)) hj.integral_prod_left
      filter_upwards [seed_continue s t 0, hj.prod_right_ae] with ω hω hi
      obtain ⟨y,hy⟩ := hω
      calc
        _ = ∫ η, M ω + (seed y η : ℝ) ∂clocks t := by
          rw [integral_add (integrable_const _) (seed_integrable t y),integral_const,
            probReal_univ,one_smul,mean_seed]
          rfl
        _ ≤ _ := by
          apply integral_mono_ae ((integrable_const _).add (seed_integrable t y)) hi
          filter_upwards [hy] with η h
          change (seed 0 ω : ℝ) + seed y η ≤ seed 0 (join (ω,η))
          exact_mod_cast h
    _ = _ := by
      rw [← integral_prod _ hj]
      exact integral_preserving (join_clocks s t) (f := M) (by unfold M; fun_prop)

theorem mean_mono : Monotone mean := by
  intro s t hst
  have h := mean_superadditive s (t-s)
  rw [add_tsub_cancel_of_le hst] at h
  exact (le_add_of_nonneg_right ((t-s).coe_nonneg.trans (mean_lower _))).trans h

end
end KPZ
