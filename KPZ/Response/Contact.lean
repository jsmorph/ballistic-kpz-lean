module

public import KPZ.Response.FreeCut

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals

variable {a r : ℝ} {t N : ℝ≥0} {x y w v : ℤ} {ξ : Timeline}

def OptimalThrough (a r : ℝ) (N : ℝ≥0) (x y w : ℤ) (ξ : Timeline) : Prop :=
  ∃ k l : ℕ, passageScore x y (ξ (a,r)) = ↑k ∧ passageScore y w (ξ (r,N)) = ↑l ∧
    seed x (ξ (a,N)) ≤ k+l

def Contact (t N : ℝ≥0) (y w v : ℤ) (ξ : Timeline) : Prop :=
  ∃ q : ℚ, (t:ℝ) < q ∧ (q:ℝ) < N ∧ ∃ z : ℤ,
    OptimalThrough 0 q N 0 z w ξ ∧ OptimalThrough t q N y z v ξ

/-- A singleton instance of (lag-meet-path) at a fixed early cut.  A near
path uses an optimal suffix from y to its rightmost terminal v.  The two
optimal portions admit a common site at a later rational time. -/
def NearMeeting (t N : ℝ≥0) (A : ℝ) (ξ : Timeline) : Prop :=
  ∀ w y v : ℤ, LastEnd 0 w (ξ (0,N)) → LastEnd y v (ξ (t,N)) →
    ∀ k : ℕ, passageScore 0 y (ξ (0,t)) = ↑k →
      (seed 0 (ξ (0,N)) : ℝ) ≤ k + (seed y (ξ (t,N)) : ℝ) + A → Contact t N y w v ξ

def SingletonMeeting (κ : ℝ) : Prop :=
  ∃ D d : ℝ, 0 < D ∧ 0 < d ∧ ∀ᶠ N : ℝ≥0 in atTop,
    ∀ t : ℝ≥0, 0 < t → (t:ℝ) ≤ (N:ℝ)/3 →
      process.real {ξ | ¬NearMeeting t N (beta (N^(1-κ))) ξ} ≤ D*(N:ℝ)^(-d)

theorem lastEnd_suffix (har : a ≤ r) (hr : r ≤ N) :
    ∀ᵐ ξ ∂process, ∀ x y w : ℤ, LastEnd x w (ξ (a,N)) → OptimalThrough a r N x y w ξ →
      LastEnd y w (ξ (r,N)) := by
  filter_upwards [cut_join har hr,seed_extend har hr,cut_depth r N,cut_depth a N]
    with ξ hj he h₀ h₁ x y w hx
  rintro ⟨k,l,hk,hl,hkl⟩
  have h₂ := he x y k hk
  have h₃ := (passageScore_eq.mp hl).le_seed (h₀ y)
  refine ⟨hl.trans (congrArg _ (show l = seed y (ξ (r,N)) by omega)),?_⟩
  intro v hv
  obtain ⟨n,hn,hn'⟩ := hj x y v _ _ hk hv
  have h₄ := (passageScore_eq.mp hn).le_seed (h₁ x)
  exact hx.2 v (hn.trans (congrArg _ (show n = seed x (ξ (a,N)) by omega)))

theorem contact_terminal (t N : ℝ≥0) :
    ∀ᵐ ξ ∂process, ∀ y w v : ℤ, LastEnd 0 w (ξ (0,N)) → LastEnd y v (ξ (t,N)) →
      Contact t N y w v ξ → w = v := by
  have hh (a : ℝ) : ∀ᵐ ξ ∂process, ∀ q : ℚ, a ≤ q → (q:ℝ) ≤ N →
      ∀ x y w : ℤ, LastEnd x w (ξ (a,N)) → OptimalThrough a q N x y w ξ →
        LastEnd y w (ξ (q,N)) := by
    refine ae_all_iff.mpr fun q => ae_all_iff.mpr fun ha => ae_all_iff.mpr fun hq => ?_
    exact lastEnd_suffix ha hq
  filter_upwards [hh 0,hh t] with ξ h₁ h₂ y w v hw hv
  rintro ⟨q,hq,hq',z,hz,hz'⟩
  exact (h₁ q (t.coe_nonneg.trans hq.le) hq'.le _ _ _ hw hz).unique
    (h₂ q hq.le hq'.le _ _ _ hv hz')

theorem optimalThrough_measurable (a r : ℝ) (N : ℝ≥0) (x y w : ℤ) :
    MeasurableSet {ξ | OptimalThrough a r N x y w ξ} := by
  simp only [OptimalThrough,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun l =>
    ((passageScore_measurable _ _ k).preimage (measurable_pi_apply _)).inter
      (((passageScore_measurable _ _ l).preimage (measurable_pi_apply _)).inter
        (measurableSet_le ((measurable_seed _).comp (measurable_pi_apply _)) measurable_const))

theorem contact_measurable (t N : ℝ≥0) (y w v : ℤ) :
    MeasurableSet {ξ | Contact t N y w v ξ} := by
  simp only [Contact,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun _ => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (MeasurableSet.iUnion fun _ =>
      (optimalThrough_measurable _ _ _ _ _ _).inter (optimalThrough_measurable _ _ _ _ _ _)))

theorem nearMeeting_measurable (t N : ℝ≥0) (A : ℝ) :
    MeasurableSet {ξ | NearMeeting t N A ξ} := by
  simp only [NearMeeting,imp_iff_or_not,Set.ofPred_forall,Set.ofPred_or]
  refine MeasurableSet.iInter fun w => MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun v => MeasurableSet.union (MeasurableSet.union ?_
      (((lastEnd_measurable _ _).preimage (measurable_pi_apply _)).compl))
      (((lastEnd_measurable _ _).preimage (measurable_pi_apply _)).compl)
  exact MeasurableSet.iInter fun k =>
    ((contact_measurable t N y w v).union (measurableSet_le
      (show Measurable (fun ξ : Timeline => (seed 0 (ξ (0,N)) : ℝ)) by fun_prop)
      (show Measurable (fun ξ : Timeline => k + (seed y (ξ (t,N)) : ℝ) + A) by fun_prop)).compl).union
      (((passageScore_measurable _ _ _).preimage (measurable_pi_apply _)).compl)

end Response

end
end KPZ
