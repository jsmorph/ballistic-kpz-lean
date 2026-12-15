module

public import KPZ.Response.LocalForcing
public import KPZ.Response.CellTilt

@[expose] public section

namespace KPZ.Response.Unfavorable

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Force
noncomputable section

variable {E J B : Box} {x : ℤ} {p q : History} {a L : ℝ}

def Down (U : Set History) : Prop := ∀ ⦃p q : History⦄, p.Sublist q → q ∈ U → p ∈ U

private theorem Down.indicator {U : Set History} (h : Down U) :
    Harris.Decreasing (U.indicator (fun _ => (1 : ℝ))) := by
  intro p q hpq
  by_cases hq : q ∈ U
  · simp [hq,h hpq hq]
  rw [indicator_of_notMem hq]
  exact (Harris.Test.indicator U p).1

theorem harris {U V : Set History} (hu : Down U) (hv : Down V) (B : Box) (t : ℝ≥0) :
    (historyLaw B t).real U * (historyLaw B t).real V ≤ (historyLaw B t).real (U ∩ V) := by
  let f := U.indicator (fun _ => (1:ℝ))
  let g := V.indicator (fun _ => (1:ℝ))
  have hf : Harris.Test f := Harris.Test.indicator U
  have hg : Harris.Test g := Harris.Test.indicator V
  have h := Harris.negative B t hf.complement hg
    (fun _ _ hs => sub_le_sub_left (hu.indicator hs) _) hv.indicator
  have he : (fun p => f p * g p) = (U ∩ V).indicator (fun _ => 1) := by
    funext p
    by_cases hx : p ∈ U <;> by_cases hy : p ∈ V <;> simp [f,g,hx,hy]
  simp only [sub_mul,one_mul] at h
  rw [integral_sub (hg.integrable _) ((hf.mul hg).integrable _),
    integral_sub (integrable_const _) (hf.integrable _),he,integral_const,probReal_univ,one_smul,
    show f = U.indicator (1 : History → ℝ) from rfl,
    show g = V.indicator (1 : History → ℝ) from rfl,
    integral_indicator_one MeasurableSet.of_discrete,
    integral_indicator_one MeasurableSet.of_discrete,
    show (fun _ : History => (1:ℝ)) = (1 : History → ℝ) from rfl,
    integral_indicator_one MeasurableSet.of_discrete] at h
  linarith only [h]

theorem harris_family (ha : 0 ≤ a) (B : Box) (t : ℝ≥0) (U : ℤ → Set History)
    (hd : ∀ j, Down (U j)) (hh : ∀ j, a ≤ (historyLaw B t).real (U j)) (J : Box) :
    a ^ J.card ≤ (historyLaw B t).real {p | ∀ j ∈ J, p ∈ U j} := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [Finset.card_insert_of_notMem hi,pow_succ']
    refine (mul_le_mul (hh i) ih (pow_nonneg ha _) measureReal_nonneg).trans ?_
    have h : Down {p | ∀ j ∈ J, p ∈ U j} := fun _ _ hpq hv j hj => hd j hpq (hv j hj)
    refine (harris (hd i) h B t).trans (measureReal_mono ?_)
    rintro p ⟨hp,hp'⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hp
    exact hp' _ hj

private theorem insert_keep {w : List Move} (h : Path p x w) (hp : p.Sublist q) :
    ∃ v, Path q x v ∧ score w ≤ score v ∧ ∀ E, inside E x v ↔ inside E x w := by
  induction hp generalizing x w with
  | slnil => exact ⟨w,h,le_rfl,fun _ => Iff.rfl⟩
  | cons i _ ih =>
    obtain ⟨v,hv,hs,hi⟩ := ih h
    by_cases hx : i = x
    · subst i
      exact ⟨.stay::v,.act .stay hv,by simp [score,Move.reward]; omega,
        fun E => ⟨fun h => (hi E).mp h.2,fun h => ⟨h.start,(hi E).mpr h⟩⟩⟩
    exact ⟨v,.skip hx hv,hs,hi⟩
  | cons_cons i _ ih =>
    cases h with
    | skip hn hw =>
      obtain ⟨v,hv,hs,hi⟩ := ih hw
      exact ⟨v,.skip hn hv,hs,hi⟩
    | act d hw =>
      obtain ⟨v,hv,hs,hi⟩ := ih hw
      exact ⟨d::v,.act d hv,Nat.add_le_add_left hs _,fun E => and_congr_right fun _ => hi E⟩

def low (J B : Box) (L : ℝ) : Set History :=
  {p | ∀ x ∈ J, ∀ w, Path p x w → inside B x w → (score w:ℝ) < L}

def trapped (J B E : Box) (L : ℝ) : Set History :=
  {p | ∀ x ∈ J, ∀ w, Path p x w → inside B x w → L ≤ score w → inside E x w}

theorem low_down (J B : Box) (L : ℝ) : Down (low J B L) := by
  intro p q h hq x hx w hw hi
  obtain ⟨v,hv,hs,he⟩ := insert_keep hw h
  exact (Nat.cast_le.mpr hs).trans_lt (hq x hx v hv ((he B).mpr hi))

theorem trapped_down (J B E : Box) (L : ℝ) : Down (trapped J B E L) := by
  intro p q h hq x hx w hw hi hs
  obtain ⟨v,hv,hv',he⟩ := insert_keep hw h
  exact (he E).mp (hq x hx v hv ((he B).mpr hi) (hs.trans (Nat.cast_le.mpr hv')))

theorem low_of_trapped (h : p ∈ trapped J B E L) (g : p ∈ low E E L) :
    p ∈ low J B L := by
  intro x hx w hw hi
  by_contra! hh
  have hv := h x hx w hw hi hh
  exact hh.not_gt (g _ hv.start _ hw hv)

end
end KPZ.Response.Unfavorable
