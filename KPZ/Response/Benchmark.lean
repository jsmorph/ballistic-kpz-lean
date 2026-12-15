module

public import KPZ.Response.ResponseWeight

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks Intervals

namespace Prizes

def prefixScore (J : Prizes) (x : ℤ) (p : Slices) := (J.arrive x p.1).unbotD 0

variable {J : Prizes} {x j : ℤ} {p : Slices}

theorem arrive_coe (hx : J.arrive x p.1 ≠ ⊥) : J.arrive x p.1 = ↑(J.prefixScore x p) := by
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hx
  rw [prefixScore,← ha,WithBot.unbotD_coe]

theorem prefix_le (hx : J.arrive x p.1 ≠ ⊥) (h : Legal p) :
    J.prefixScore x p + flatLevel x p.2 ≤ J.free (join p) := by
  have he := J.through_le_free h x
  rwa [through,arrive_coe hx,← WithBot.coe_add,WithBot.coe_le_coe] at he

theorem Wins.eq (hx : J.Wins x p) :
    J.prefixScore x p + flatLevel x p.2 = J.free (join p) := by
  have hr := hx.reached
  rwa [Wins,through,arrive_coe hr,← WithBot.coe_add,WithBot.coe_eq_coe] at hx

theorem arrive_mono_ring (J : Prizes) (h : Marked p) (j x : ℤ) :
    J.arrive x p.1 ≤ J.arrive x (after j p).1 := by
  by_cases hj : x = j
  · subst x
    rw [J.arrive_at h]
    exact le_add_of_nonneg_right (by exact_mod_cast (zero_le_one : (0:ℝ) ≤ 1))
  · exact J.arrive_fixed h hj

theorem free_mono_ring (J : Prizes) (h : Marked p) (j : ℤ) :
    J.free (join p) ≤ J.free (join (before j p)) := by
  obtain ⟨x,hx⟩ := J.wins_exists h.legal
  have hc : flatLevel x p.2 ≤ flatLevel x (before j p).2 := by
    by_cases hj : x = j
    · subst x
      have := (Link.stay j).continue_le h
      norm_num at this
      linarith
    · exact (flat_before_eq h hj).ge
  have hl := J.through_le_free (h.before j) x
  refine WithBot.coe_le_coe.mp ((Eq.ge hx).trans ?_)
  exact (add_le_add_right (WithBot.coe_le_coe.mpr hc) (J.arrive x p.1)).trans hl

end Prizes

namespace Experiment

def benchmark (e : Experiment κ) (b : ℝ) (p : Slices) :=
  max (e.A.free (join p)) (e.B.free (join p) + b)

def freeGap (e : Experiment κ) (p : Slices) := e.A.free (join p) - e.B.free (join p)

/-- Only the decrease in the continuation under a one-site shift at
a reachable position is used from the bound R in (plc-near). -/
def Gradient (e : Experiment κ) (p : Slices) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ x, e.A.arrive x p.1 ≠ ⊥ ∨ e.B.arrive x p.1 ≠ ⊥ →
    flatLevel x p.2 - flatLevel (x-1) p.2 ≤ R

variable {e : Experiment κ} {z x j : ℤ} {b R : ℝ} {p : Slices}

theorem Gradient.offer_lower (hg : e.Gradient p R) (h : Marked p) (j : ℤ)
    {a : ℝ} (ha : (↑a : WithBot ℝ) ≤ (e.offer b x p.1).value) :
    a + flatLevel x p.2 - R ≤ e.G b (after j p) := by
  let O := e.offer b x (after j p).1
  have ho : (e.offer b x p.1).value ≤ O.value :=
    max_le_max (e.A.arrive_mono_ring h j x) (add_le_add_left (e.B.arrive_mono_ring h j x) _)
  have ht : flatLevel x p.2 - flatLevel (O.target x) p.2 ≤ R := by
    unfold Offer.target
    split
    · exact hg.2 x (active_iff.mp (bot_lt_iff_ne_bot.mp
        ((WithBot.bot_lt_coe a).trans_le ha)))
    · simpa using hg.1
  have hh := (add_le_add_left (ha.trans ho)
    (↑(flatLevel (O.target x) p.2) : WithBot ℝ)).trans (e.le_G b (h.after j).left x)
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at hh
  linarith

theorem Gradient.lower (hg : e.Gradient p R) (h : Marked p) (j : ℤ) (b : ℝ) :
    e.benchmark b p - R ≤ e.G b (after j p) := by
  obtain ⟨x,hx⟩ := e.A.wins_exists h.legal
  obtain ⟨y,hy⟩ := e.B.wins_exists h.legal
  have ha : (↑(e.A.prefixScore x p) : WithBot ℝ) ≤ (e.offer b x p.1).value :=
    (Prizes.arrive_coe hx.reached).ge.trans (le_max_left _ _)
  have hb : (↑(e.B.prefixScore y p + b) : WithBot ℝ) ≤ (e.offer b y p.1).value := by
    rw [WithBot.coe_add,← Prizes.arrive_coe hy.reached]
    exact le_max_right _ _
  rw [benchmark,← max_sub_sub_right]
  exact max_le (by rw [← hx.eq]; exact hg.offer_lower h j ha)
    (by linarith only [hy.eq,hg.offer_lower h j hb])

theorem freeGap_measurable (e : Experiment κ) : Measurable e.freeGap :=
  (e.A.measurable_free.comp measurable_join).sub (e.B.measurable_free.comp measurable_join)

theorem benchmark_measurable (e : Experiment κ) :
    Measurable (fun r : ℝ × Slices => e.benchmark r.1 r.2) :=
  (e.A.measurable_free.comp (measurable_join.comp measurable_snd)).sup
    ((e.B.measurable_free.comp (measurable_join.comp measurable_snd)).add measurable_fst)

theorem benchmark_left (e : Experiment κ) (p : Slices) (b : ℝ) :
    e.A.free (join p) ≤ e.benchmark b p := le_max_left _ _

theorem benchmark_right (e : Experiment κ) (p : Slices) (b : ℝ) :
    e.B.free (join p) + b ≤ e.benchmark b p := le_max_right _ _

end Experiment

end Response

end
end KPZ
