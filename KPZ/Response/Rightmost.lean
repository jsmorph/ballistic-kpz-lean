module

public import KPZ.Fields.Planar
public import KPZ.ScoreIntegrability

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Fields

/-- A departure path from x to z attains the free score. -/
def FreeEnd (x z : ℤ) (ω : Slice) := passageScore x z ω = ↑(seed x ω)

def LastEnd (x z : ℤ) (ω : Slice) :=
  FreeEnd x z ω ∧ ∀ w, FreeEnd x w ω → w ≤ z

def CommonEnd (R : ℕ) (ω : Slice) :=
  ∃ z : ℤ, ∀ x ∈ window 0 R, LastEnd x z ω

variable {x y z w : ℤ} {ω : Slice}

theorem freeEnd_measurable (x z : ℤ) : MeasurableSet {ω | FreeEnd x z ω} := by
  let : MeasurableSpace (WithBot ℕ) := ⊤
  have h : Measurable (passageScore x z) := by
    apply measurable_to_countable'
    intro k
    cases k using WithBot.recBotCoe with
    | bot => exact measurable_unreachable x z
    | coe k => exact passageScore_measurable x z k
  exact measurableSet_eq_fun h ((Measurable.of_discrete (f := fun k : ℕ => (k : WithBot ℕ))).comp
    (measurable_seed x))

theorem lastEnd_measurable (x z : ℤ) : MeasurableSet {ω | LastEnd x z ω} := by
  simp only [LastEnd,Set.ofPred_and,Set.ofPred_forall,imp_iff_or_not]
  refine (freeEnd_measurable _ _).inter (MeasurableSet.iInter fun w => ?_)
  simp only [Set.ofPred_or]
  exact (MeasurableSet.const _).union (freeEnd_measurable _ _).compl

theorem commonEnd_measurable (R : ℕ) : MeasurableSet {ω | CommonEnd R ω} := by
  simp only [CommonEnd,Set.ofPred_exists,Set.ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => lastEnd_measurable _ _

theorem freeEnd_exists (hd : FiniteDepth ω x) : ∃ z, FreeEnd x z ω := by
  obtain ⟨B,w,hp,hs⟩ := hd.attained
  obtain ⟨k,hk,h₁⟩ := score_above ((Reversal.score_threshold hd
    (y := endpoint x w)).mpr ⟨B,w,hp,rfl,hs.ge⟩)
  have h₂ := (passageScore_eq.mp hk).le_seed hd
  exact ⟨_,hk.trans (congrArg _ (le_antisymm h₂ h₁))⟩

theorem lastEnd_exists (hd : FiniteDepth ω x) : ∃ z, LastEnd x z ω := by
  let S := {z | FreeEnd x z ω}
  have hS : S.Nonempty := freeEnd_exists hd
  obtain ⟨n,hn⟩ := score_support hd
  have hf : S.Finite := (window x n).finite_toSet.subset (fun z hz =>
    mem_window.mpr ((Nat.le_add_right _ _).trans (hn z _ hz)))
  exact ⟨sSup S,hS.csSup_mem hf,fun _ h => le_csSup hf.bddAbove h⟩

theorem LastEnd.unique (h : LastEnd x z ω) (h' : LastEnd x w ω) : z = w :=
  le_antisymm (h'.2 z h.1) (h.2 w h'.1)

theorem LastEnd.mono (hc : Consistent ω) (hd : ∀ i, FiniteDepth ω i)
    (h : LastEnd x z ω) (h' : LastEnd y w ω) (hxy : x ≤ y) : z ≤ w := by
  by_contra! he
  obtain ⟨k,l,hk,hl,h₁⟩ := passage_exchange hc hd hxy he.le h.1 h'.1
  have h₂ := (passageScore_eq.mp hk).le_seed (hd x)
  have h₃ := (passageScore_eq.mp hl).le_seed (hd y)
  exact he.not_ge (h'.2 z (hl.trans (congrArg _ (show l = seed y ω by omega))))

theorem commonEnd_of_extremes (hc : Consistent ω) (hd : ∀ i, FiniteDepth ω i)
    {R : ℕ} (hl : LastEnd (-R) z ω) (hr : LastEnd R z ω) : CommonEnd R ω := by
  refine ⟨z,?_⟩
  intro i hi
  rw [mem_window] at hi
  obtain ⟨w,hw⟩ := lastEnd_exists (hd i)
  have he := le_antisymm (hw.mono hc hd hr (by omega)) (hl.mono hc hd hw (by omega))
  exact he ▸ hw

end Response

end
end KPZ
