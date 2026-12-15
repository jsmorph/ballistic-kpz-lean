module

public import KPZ.Encounter.AllCuts
public import KPZ.Encounter.Basic

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration
open Response.Coordinates
open Response.Coordinates.Annulus
open Truncation

variable {e : Experiment} {J : Prizes} {n N a : ℝ≥0} {D L R g : ℝ}
  {p : Marks.Slices} {z x y : ℤ} {k : ℕ}

def Ready (e : Experiment) (n : ℝ≥0) (D L R : ℝ) (z : ℤ) (p : Marks.Slices) :=
  0 < e.combined z p ∧ p ∉ exception n 0 D ∧ Close e.A z p L R ∧ Close e.B z p L R

theorem close_measurable (J : Prizes) (z : ℤ) (L R : ℝ) :
    MeasurableSet {p | Close J z p L R} := by
  have hm (x y : ℤ) (k : ℕ) : Measurable (J.optionScore x y k) :=
    ((J.measurable_arrive _).comp measurable_fst).add
      (measurable_bot_coe.comp (measurable_const.add ((measurable_flatLevel _).comp measurable_snd)))
  simp only [Close,Set.ofPred_forall,imp_iff_or_not,Set.ofPred_or]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun k => ((MeasurableSet.const _).union (measurableSet_le
      (measurable_bot_coe.comp ((J.measurable_free.comp Intervals.measurable_join).sub
        measurable_const)) (hm x y k)).compl).union (MeasurableSet.iInter fun _ => MeasurableSet.const _)

theorem ready_measurable (e : Experiment) (n : ℝ≥0) (D L R : ℝ) (z : ℤ) :
    MeasurableSet {p | Ready e n D L R z p} :=
  (measurableSet_lt measurable_const (e.combined_measurable z)).inter
    ((exception_measurable n 0 D).compl.inter ((close_measurable _ _ _ _).inter
      (close_measurable _ _ _ _)))

theorem exception_at_site (h : p ∉ exception n 0 D) (z : ℤ) : p ∉ exception n z D := by
  rintro (h'|⟨_,h'⟩)
  · obtain ⟨i,hi,B,w,hw,hl⟩ := Set.mem_iUnion₂.mp h'
    refine h (.inl (Set.mem_biUnion hi ⟨B,w,hw,lt_of_le_of_lt ?_ hl⟩))
    simp only [distanceLimit,Int.natAbs_zero,Nat.cast_zero,max_eq_left (by positivity :
      0 ≤ (n:ℝ)^4)]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
  · exact h (.inr ⟨mem_sites.mpr (by simp),h'⟩)

theorem prize_sites {T : ℕ} (he : e.Admissible T g) (hJ : J = e.A ∨ J = e.B) :
    ∀ i ∈ J.indices, J.site i ∈ window 0 T := by
  rcases hJ with rfl|rfl
  · exact fun i hi => (he.2 i hi).1
  · simpa [Experiment.B] using he.1

theorem option_near (hn : 8 ≤ (n:ℝ)) (hs : ∀ i ∈ J.indices, J.site i ∈ sources n)
    (h : p ∉ exception n 0 D) (hD : 0 ≤ D) (hL : 4+3*D ≤ L)
    (ha : Allowed z x y k) (ho : ↑(J.free (KPZ.join p)-5*L) ≤ J.optionScore x y k p) :
    J.arrive x p.1 ≠ ⊥ ∧ J.free (KPZ.join p) - J.prefixScore x p - flatLevel x p.2 ≤ 8*L := by
  have hr : J.arrive x p.1 ≠ ⊥ := (WithBot.add_ne_bot.mp (lt_of_lt_of_le
    (WithBot.bot_lt_coe _) ho).ne').1
  obtain ⟨hx,hy,hk⟩ := Geometry.option_step (x := x+(-z)) (z := y+(-z))
    (by simpa only [add_neg_cancel] using ha.translate (-z))
  have hx' : x ∈ sites n := by
    have hh := arrive_short (z := 0) hn hs (fun h' => h (.inl h')) hr
    simpa [mem_sites] using hh.le
  have hd := slope_le (ω := p.2) (fun h' => h (.inr ⟨mem_sites.mpr (by simp),h'⟩))
    hx' (y := y) (by omega)
  rw [Prizes.optionScore,Prizes.arrive_coe (p := p) hr,← WithBot.coe_add,
    WithBot.coe_le_coe] at ho
  exact ⟨hr,by linarith only [ho,(abs_le.mp hd).1,hD,hL,show (k:ℝ) ≤ 1 by exact_mod_cast hk]⟩

theorem eligible_at {ξ : Timeline} (h₁ : p = (ξ (0,a),ξ (a,N)))
    (h₂ : KPZ.join p = ξ (0,N))
    (hr : J.arrive x p.1 ≠ ⊥) (hh : J.free (KPZ.join p) - J.prefixScore x p -
      flatLevel x p.2 ≤ 8*L) :
    Eligible J a N (8*L) x ξ := by
  obtain ⟨i,hi,k,hk,hk'⟩ := Prizes.arrive_attained (Prizes.arrive_coe (p := p) hr)
  rw [← hk',h₂] at hh
  subst p
  refine ⟨i,hi,k,hk,?_⟩
  dsimp only at hh
  linarith only [hh]

theorem close_at {ξ : Timeline} (hn : 8 ≤ (n:ℝ))
    (hs : ∀ i ∈ J.indices, J.site i ∈ sources n)
    (h : p ∉ exception n 0 D) (hD : 0 ≤ D) (hL : 4+3*D ≤ L)
    (h₁ : p = (ξ (0,a),ξ (a,N))) (h₂ : KPZ.join p = ξ (0,N))
    (h₃ : Narrow J a N (8*L) (R/2) ξ) (hR : 6 ≤ R)
    (hx : x = z ∨ x = z+1) (hr : J.arrive x p.1 ≠ ⊥)
    (hh : J.free (KPZ.join p) - J.prefixScore x p - flatLevel x p.2 ≤ L) :
    Close J z p L R := by
  have he := eligible_at h₁ h₂ hr (hh.trans (by linarith only [hL,hD]))
  intro u v l ha ho
  obtain ⟨hu,hp⟩ := option_near hn hs h hD hL ha ho
  have hd := abs_le.mp (h₃ u x (eligible_at h₁ h₂ hu hp) he)
  obtain ⟨hv,hv',_⟩ := Geometry.option_step (x := u+(-z)) (z := v+(-z))
    (by simpa only [add_neg_cancel] using ha.translate (-z))
  have hh' : (u:ℝ)-2 ≤ v ∧ (v:ℝ) ≤ u+2 := by
    exact_mod_cast (show u-2 ≤ v ∧ v ≤ u+2 by omega)
  have h₄ : (z:ℝ) ≤ x ∧ (x:ℝ) ≤ z+1 := by exact_mod_cast (show z ≤ x ∧ x ≤ z+1 by omega)
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith only [hd,hh',h₄,hR]

theorem ready_at {ξ : Timeline} (hn : 8 ≤ (n:ℝ)) (he : e.Admissible ⌊(n:ℝ)^2⌋₊ g)
    (hp : Marks.Marked p) (h : p ∉ exception n 0 D) (hD : 0 ≤ D) (hL : 4+3*D ≤ L)
    (h₁ : p = (ξ (0,a),ξ (a,N))) (h₂ : KPZ.join p = ξ (0,N))
    (h₃ : Narrow e.A a N (8*L) (R/2) ξ) (h₄ : Narrow e.B a N (8*L) (R/2) ξ)
    (hR : 6 ≤ R) (hz : 0 < e.combined z p) : Ready e n D L R z p := by
  obtain ⟨_,⟨b,hb⟩,hl,hr⟩ := Experiment.has_near hn he hp hD hL h hz
  exact ⟨hz,h,close_at hn (prize_sites he (.inl rfl)) h hD hL h₁ h₂ h₃ hR
    (.inl rfl) hb.left hl,close_at hn (prize_sites he (.inr rfl)) h hD hL h₁ h₂ h₄ hR
    (.inr rfl) hb.right hr⟩

theorem Ready.bulk {q : Sample} {ρ τ : ℝ} (hn : 8 ≤ (n:ℝ))
    (he : e.Admissible ⌊(n:ℝ)^2⌋₊ g)
    (hD : 0 ≤ D) (hL : 4+3*D ≤ L)
    (hp : Marks.Marked (cuts N q))
    (h : Ready e n D L (τ*spatialWidth (n^(1-ρ/2))) q.1.1 (cuts N q))
    (hs : (n:ℝ)^(1-ρ/8) ≤ q.1.2) (ht : q.1.2 ≤ (N:ℝ)/2) :
    Bulk e n N ρ τ L q := by
  have hh : cuts N q ∉ exception n 0 D := h.2.1
  obtain ⟨hz,hne⟩ := Experiment.has_near hn he hp hD hL hh h.1
  have hs' : 0 ≤ q.1.2 := le_trans (by positivity) hs
  have ht' := ht.trans (half_le_self N.coe_nonneg)
  refine ⟨hs,ht,hz,?_⟩
  intro S hy ha h₀ hb
  refine ⟨Geometry.witnesses hy ha h₀ hb hs' ht' hne,?_⟩
  intro J hj
  refine ⟨Geometry.maximal hy ha h₀ hb hs' ht' hn hz (prize_sites he hj) hp
    (exception_at_site hh _) (by linarith only [hD,hL]),?_⟩
  rcases hj with rfl|rfl
  · exact h.2.2.1
  · exact h.2.2.2

end
end KPZ.Encounter
