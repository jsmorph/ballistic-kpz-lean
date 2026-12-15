module

public import KPZ.Response.Confinement

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Intervals

namespace CutFrame

/-- Agreement of the clocks in the common cylinder between the windows. -/
def Interior (F G : CutFrame) (z t : ℤ) (R : ℕ) : Prop :=
  G.1.2 (window (z+t) R) = (F.1.2 (window z R)).map (Equiv.addRight t) ∧
    G.2.1 (window (z+t) R) = (F.2.1 (window z R)).map (Equiv.addRight t)

def Suffix (F G : CutFrame) (z t : ℤ) (r : ℕ) (b : ℝ) : Prop :=
  ∀ x ∈ window z r, flatLevel (x+t) G.2.2 = flatLevel x F.2.2 + b

variable {F G : CutFrame} {z t : ℤ} {r R : ℕ} {b : ℝ}

theorem Interior.symm (h : F.Interior G z t R) : G.Interior F (z+t) (-t) R := by
  simp [Interior,h.1,h.2]

theorem Suffix.symm (h : F.Suffix G z t r b) : G.Suffix F (z+t) (-t) r (-b) := by
  intro x hx
  have hh := h (x + -t) (by rw [mem_window] at hx ⊢; omega)
  simp only [add_assoc,neg_add_cancel,add_zero] at hh
  linarith only [hh]

end CutFrame

namespace Prizes

def Prefix (J K : Prizes) (F G : CutFrame) (z t : ℤ) (r : ℕ) (a : ℝ) : Prop :=
  ∀ x ∈ window z r, K.arrive (x+t) G.1.1 = J.arrive x F.1.1 + ↑a

structure Matching (J K : Prizes) (F G : CutFrame) (z t : ℤ) (r R : ℕ) (a b : ℝ) : Prop where
  source : F.Valid
  target : G.Valid
  interior : F.Interior G z t R
  front : J.Prefix K F G z t r a
  back : F.Suffix G z t r b

variable {F G : CutFrame} {J K : Prizes} {z t x w : ℤ} {r R k : ℕ} {a b L : ℝ}

theorem Prefix.symm (h : J.Prefix K F G z t r a) : K.Prefix J G F (z+t) (-t) r (-a) := by
  intro x hx
  have hh := h (x + -t) (by rw [mem_window] at hx ⊢; omega)
  simp only [add_assoc,neg_add_cancel,add_zero] at hh
  rw [hh,add_assoc,← WithBot.coe_add,add_neg_cancel,WithBot.coe_zero,add_zero]

theorem Matching.symm (h : J.Matching K F G z t r R a b) :
    K.Matching J G F (z+t) (-t) r R (-a) (-b) :=
  ⟨h.target,h.source,h.interior.symm,h.front.symm,h.back.symm⟩

theorem Matching.option_le (h : J.Matching K F G z t r R a b) (hc : J.Confined F z r R L)
    (hk : Allowed z x w k) (hx : ↑(J.free (join F.slices)-5*L) ≤ J.optionScore x w k F.slices) :
    J.optionScore x w k F.slices + ↑(a+b) ≤ K.optionScore (x+t) (w+t) k G.slices := by
  have hr : J.arrive x F.slices.1 ≠ ⊥ :=
    (WithBot.add_ne_bot.mp ((WithBot.bot_lt_coe _).trans_le hx).ne').1
  obtain ⟨i,u,v,hu,hv,rfl,he⟩ := option_attained h.source hr w k
  obtain ⟨hi,hj,hu',hv'⟩ := hc i u w v k hu hv hk (hx.trans_eq he)
  obtain ⟨m,hm,hm'⟩ := hu.shift_score h.source.1.second hu' h.interior.1 (h.target.1.right _)
  obtain ⟨n,hn,hn'⟩ := hv.shift_score h.source.2.1.first hv' h.interior.2 (h.target.2.1.left _)
  have h₁ := K.arrive_join h.target.1 hm
  have h₂ : n + flatLevel (endpoint w v+t) G.2.2 ≤ flatLevel (w+t) (join G.2) := by
    unfold flatLevel
    exact_mod_cast h.target.2.1.seed_le hn
  rw [h.front i hi] at h₁
  rw [h.back _ hj] at h₂
  rw [he,optionPath,optionScore]
  refine le_trans ?_ (add_le_add_left h₁ _)
  have hu₁ : (score u : ℝ) ≤ m := by exact_mod_cast hm'
  have hv₁ : (score v : ℝ) ≤ n := by exact_mod_cast hn'
  simp only [add_assoc,← WithBot.coe_add,CutFrame.slices]
  exact add_le_add_right (WithBot.coe_le_coe.mpr (by linarith only [h₂,hu₁,hv₁])) _

theorem Matching.free_le (h : J.Matching K F G z t r R a b) (hc : J.Confined F z r R L)
    (hL : 0 ≤ L) : J.free (join F.slices) + (a+b) ≤ K.free (join G.slices) := by
  obtain ⟨x,hx⟩ := J.wins_exists h.source.2.2.legal
  have he : J.optionScore x x 0 F.slices = ↑(J.free (join F.slices)) := by
    simpa only [optionScore,Nat.cast_zero,zero_add,through] using (show J.through x F.slices = _ from hx)
  have hh := h.option_le hc (Allowed.straight z x)
    ((WithBot.coe_le_coe.mpr (by linarith : J.free (join F.slices)-5*L ≤ _)).trans_eq he.symm)
  rw [he,← WithBot.coe_add] at hh
  simp only [optionScore,Nat.cast_zero,zero_add] at hh
  exact WithBot.coe_le_coe.mp (hh.trans (K.through_le_free h.target.2.2.legal _))

theorem Matching.free_eq (h : J.Matching K F G z t r R a b) (hc : J.Confined F z r R L)
    (hc' : K.Confined G (z+t) r R L) (hL : 0 ≤ L) :
    K.free (join G.slices) - J.free (join F.slices) = a+b := by
  linarith only [h.free_le hc hL,h.symm.free_le hc' hL]

theorem Matching.aligned (h : J.Matching K F G z t r R a b) (hc : J.Confined F z r R L)
    (hc' : K.Confined G (z+t) r R L) (hL : 0 ≤ L) :
    J.OptionMatch K F.slices G.slices z t (J.free (join F.slices)-5*L)
      (K.free (join G.slices)-J.free (join F.slices)) := by
  intro x w k hk
  have he := h.free_eq hc hc' hL
  rw [he]
  refine Aligned.of_lower (h.option_le hc hk) ?_
  intro hg
  rw [show J.free (join F.slices)-5*L+(a+b) = K.free (join G.slices)-5*L by linarith only [he]]
    at hg
  simpa only [add_neg_cancel_right,neg_add] using h.symm.option_le hc' (hk.translate t) hg

end Prizes

end Response

end
end KPZ
