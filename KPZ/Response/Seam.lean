module

public import KPZ.Response.GapComparison

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks

namespace Experiment

def Ordinary (e : Experiment κ) (b : ℝ) : Prop :=
  ∀ i j : ℤ, ∀ k l : ℕ, (k:ℝ) + e.reward i ≠ (l:ℝ) + e.B.reward j + b

def Seam (e : Experiment κ) (z : ℤ) (b : ℝ) (ω : Slice) : Prop :=
  (e.offer b z ω).right < (e.offer b z ω).left ∧
    (e.offer b (z+1) ω).left < (e.offer b (z+1) ω).right

def u (e : Experiment κ) (z : ℤ) (ω : Slice) := (e.A.arrive z ω).unbotD 0

def v (e : Experiment κ) (z : ℤ) (b : ℝ) (ω : Slice) :=
  (e.B.arrive (z+1) ω).unbotD 0 + b

def vacancy (e : Experiment κ) (z y : ℤ) (b : ℝ) (ω : Slice) :=
  if e.u z ω < e.v z b ω then y-1 else y

def extra (e : Experiment κ) (z y : ℤ) (b : ℝ) (p : Slices) :=
  min (e.u z p.1) (e.v z b p.1) + flatLevel (e.vacancy z y b p.1) p.2

open Classical in
def xTerm (e : Experiment κ) (z j y : ℤ) (b : ℝ) (p : Slices) :=
  if e.Seam z b p.1 then max (e.extra z y b p - e.G b (after j p)) 0 else 0

def density (e : Experiment κ) (z : ℤ) (b : ℝ) (p : Slices) :=
  e.xTerm z z (z+1) b p + e.xTerm z (z+1) z b p

variable {e : Experiment κ} {x y z j : ℤ} {b : ℝ} {p : Slices} {ω : Slice}

theorem ordinary (e : Experiment κ) : ∀ᵐ b ∂volume, e.Ordinary b := by
  unfold Ordinary
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ?_
  rw [ae_iff]
  apply measure_mono_null _ (measure_singleton ((k:ℝ)+e.reward i-l-e.B.reward j))
  intro b hb
  rw [Set.mem_ofPred_eq,not_not] at hb
  apply Set.mem_singleton_iff.mpr
  linarith

theorem Ordinary.unequal (ho : e.Ordinary b) (hx : (e.offer b x ω).left ≠ ⊥) (y : ℤ) :
    (e.offer b x ω).left ≠ (e.offer b y ω).right := by
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hx
  obtain ⟨i,_,k,hk,hi⟩ := Prizes.arrive_attained (J := e.A) ha.symm
  change (k:ℝ) + e.reward i = a at hi
  rw [← ha]
  change ↑a ≠ e.B.arrive y ω + ↑b
  intro he
  have hn : e.B.arrive y ω ≠ ⊥ := (WithBot.add_ne_bot.mp (he ▸ WithBot.coe_ne_bot)).1
  obtain ⟨d,hd⟩ := WithBot.ne_bot_iff_exists.mp hn
  obtain ⟨j,_,l,_,hj⟩ := Prizes.arrive_attained hd.symm
  rw [← hd,← WithBot.coe_add,WithBot.coe_eq_coe] at he
  exact ho i j k l (by rw [hi,hj,he])

theorem Seam.lower (hs : e.Seam z b ω) : (e.offer b z ω).Lower := hs.1.le

theorem Seam.upper (hs : e.Seam z b ω) : ¬(e.offer b (z+1) ω).Lower := hs.2.not_ge

theorem Seam.left (hs : e.Seam z b ω) : e.A.arrive z ω ≠ ⊥ :=
  (bot_le.trans_lt hs.1).ne'

theorem Seam.right (hs : e.Seam z b ω) : e.B.arrive (z+1) ω ≠ ⊥ :=
  (WithBot.add_ne_bot.mp (bot_le.trans_lt hs.2).ne').1

theorem Seam.left_eq (hs : e.Seam z b ω) : (e.offer b z ω).value = ↑(e.u z ω) := by
  rw [Offer.lower_value hs.lower]
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hs.left
  change e.A.arrive z ω = _
  rw [u,← ha,WithBot.unbotD_coe]

theorem Seam.right_eq (hs : e.Seam z b ω) :
    (e.offer b (z+1) ω).value = ↑(e.v z b ω) := by
  rw [Offer.upper_value hs.upper]
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hs.right
  change e.B.arrive (z+1) ω + ↑b = _
  rw [v,← ha,WithBot.unbotD_coe,WithBot.coe_add]

theorem Seam.ne (hs : e.Seam z b ω) (ho : e.Ordinary b) : e.u z ω ≠ e.v z b ω := by
  intro he
  have hh := hs.left_eq.trans ((congrArg (fun a : ℝ => (a : WithBot ℝ)) he).trans hs.right_eq.symm)
  rw [Offer.lower_value hs.lower,Offer.upper_value hs.upper] at hh
  exact ho.unequal (x := z) (ω := ω) hs.left _ hh

theorem Seam.discard (hs : e.Seam z b p.1) (y : ℤ) :
    (e.offer b z p.1).discard (e.offer b (z+1) p.1) y (continuation p) =
      ↑(e.extra z y b p) := by
  rw [Offer.discard,ite_eq_left hs.lower,ite_eq_right hs.upper,hs.left_eq,hs.right_eq]
  simp only [extra,vacancy,Offer.extra,Offer.vacancy,continuation,
    ← WithBot.coe_min,WithBot.coe_lt_coe,WithBot.coe_add]

theorem no_discard (he : e.Separated) (h : Marked p) (ho : e.Ordinary b)
    (hs : ¬ e.Seam z b p.1) (y : ℤ) :
    (e.offer b z p.1).discard (e.offer b (z+1) p.1) y (continuation p) = ⊥ := by
  by_cases hx : (e.offer b z p.1).Active
  swap
  · exact Offer.discard_inactive hx _ _ _
  by_cases hy : (e.offer b (z+1) p.1).Active
  swap
  · rw [Offer.discard_comm,Offer.discard_inactive hy]
  by_cases hl : (e.offer b (z+1) p.1).Lower
  · have hl' := lower_mono he h.1.1 h.legal.left (show z ≤ z+1 by omega) hy hl
    simp [Offer.discard,hl,hl']
  have hl' : ¬(e.offer b z p.1).Lower := by
    intro hg
    have hn : (e.offer b z p.1).left ≠ ⊥ := by rwa [← Offer.lower_value hg]
    exact hs ⟨lt_of_le_of_ne hg (ho.unequal hn _).symm,lt_of_not_ge hl⟩
  simp [Offer.discard,hl,hl']

theorem xTerm_nonneg (e : Experiment κ) (z j y : ℤ) (b : ℝ) (p : Slices) :
    0 ≤ e.xTerm z j y b p := by unfold xTerm; split <;> simp

theorem density_nonneg (e : Experiment κ) (z : ℤ) (b : ℝ) (p : Slices) :
    0 ≤ e.density z b p :=
  add_nonneg (e.xTerm_nonneg _ _ _ _ _) (e.xTerm_nonneg _ _ _ _ _)

theorem seam_measurable (e : Experiment κ) (z : ℤ) :
    MeasurableSet {r : ℝ × Slices | e.Seam z r.1 r.2.1} := by
  have ha (x : ℤ) : Measurable (fun r : ℝ × Slices => (e.offer r.1 x r.2.1).left) :=
    (e.A.measurable_arrive x).comp measurable_snd.fst
  have hb (x : ℤ) : Measurable (fun r : ℝ × Slices => (e.offer r.1 x r.2.1).right) :=
    ((e.B.measurable_arrive x).comp measurable_snd.fst).add (measurable_bot_coe.comp measurable_fst)
  exact (measurableSet_lt (hb _) (ha _)).inter (measurableSet_lt (ha _) (hb _))

theorem extra_measurable (e : Experiment κ) (z y : ℤ) :
    Measurable (fun r : ℝ × Slices => e.extra z y r.1 r.2) := by
  have hu : Measurable (fun r : ℝ × Slices => e.u z r.2.1) :=
    (measurable_unbotD _).comp ((e.A.measurable_arrive _).comp measurable_snd.fst)
  have hv : Measurable (fun r : ℝ × Slices => e.v z r.1 r.2.1) :=
    ((measurable_unbotD _).comp ((e.B.measurable_arrive _).comp measurable_snd.fst)).add
      measurable_fst
  have he (r : ℝ × Slices) : flatLevel (e.vacancy z y r.1 r.2.1) r.2.2 =
      if e.u z r.2.1 < e.v z r.1 r.2.1 then flatLevel (y-1) r.2.2 else flatLevel y r.2.2 := by
    unfold vacancy
    split <;> rfl
  simp only [extra,he]
  exact (hu.inf hv).add (Measurable.ite (measurableSet_lt hu hv)
    ((measurable_flatLevel _).comp measurable_snd.snd)
    ((measurable_flatLevel _).comp measurable_snd.snd))

theorem xTerm_measurable (e : Experiment κ) (z j y : ℤ) :
    Measurable (fun r : ℝ × Slices => e.xTerm z j y r.1 r.2) := by
  have hg := e.G_joint.comp (show Measurable (fun r : ℝ × Slices => (r.1,after j r.2)) from
    measurable_fst.prodMk ((measurable_after j).comp measurable_snd))
  exact Measurable.ite (e.seam_measurable z) (((e.extra_measurable z y).sub hg).sup
    measurable_const) measurable_const

theorem density_measurable (e : Experiment κ) (z : ℤ) :
    Measurable (fun r : ℝ × Slices => e.density z r.1 r.2) :=
  (e.xTerm_measurable _ _ _).add (e.xTerm_measurable _ _ _)

end Experiment

end Response

end
end KPZ
