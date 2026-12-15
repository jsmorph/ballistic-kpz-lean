module

public import KPZ.Delay.Theorem
public import KPZ.Response.CylinderMeeting
public import KPZ.Range.Theorem

@[expose] public section

namespace KPZ.Delay.Uniform

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Response Equilibrium
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {ω : Slice} {t n s T : ℝ≥0} {m M U L H : ℕ}
  {x y d : ℤ} {p q : History} {A B C D ε u r δ η : ℝ}

open Response.Exposure (Meets)

def prizes (d : ℤ) : Ramp.Prices where
  pay x _ p := (x = 0 ∨ x = d) ∧ p = 0
  bounded := ⟨0,le_rfl,fun _ _ _ h => h.2.le⟩

private theorem through {a b : List Move} (ha : Path p x a) (he : endpoint x a = y)
    (hb : Path q y b) (hs : best (p ++ q) x ≤ score (a ++ b)) :
    Through x p q y := by
  have hl : Leg p x y (score a) := ⟨a,ha,he,le_rfl⟩
  rw [score_append] at hs
  exact ⟨score a,hl,le_antisymm (hs.trans (Nat.add_le_add_left hb.le_best _))
    (best_continue hl q)⟩

private theorem ends {w f : List Move} (h : Meets 0 w d f p)
    (hw : best p 0 ≤ score w) (hf : best p d ≤ score f) :
    Delay.Contact d p [] := by
  obtain ⟨p,q,a,b,c,e,y,rfl,rfl,rfl,ha,hc,h₀,hd,hb,he⟩ := h
  have hm : Delay.Contact d p q := ⟨y,through ha h₀ hb hw,through hc hd he hf⟩
  exact (show Delay.Contact d p (q ++ []) by simpa using hm).forward

private theorem interior {E : Box} {w : List Move} (hb : Range.Bounded T C u r ω)
    (hx : |(x:ℝ)| ≤ spatialWidth T) (hw : Path (ω E) x w)
    (hl : speed*T-A*beta T ≤ (score w:ℝ)) (hC : 0 ≤ C) :
    inside (window 0 ⌊C*(1+A+C*r^u)*spatialWidth T⌋₊) x w := by
  have h₀ : (speed*T-score w)/beta T ≤ A := (div_le_iff₀ (beta_pos _)).mpr (by linarith)
  refine Range.inside_of_prefix fun a b h => mem_window.mpr (Nat.le_floor ?_)
  rw [sub_zero,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  apply ((hb x hx E w hw).2 a b h).trans
  have ht := (abs_nonneg _).trans hx
  gcongr

private theorem contender (hc : Consistent ω) (hd : FiniteDepth ω x)
    (hb : Range.Bounded T C u r ω) (hC : 0 ≤ C) (hx : |(x:ℝ)| ≤ spatialWidth T)
    (hl : speed*T-A*beta T ≤ flatLevel x ω)
    (hM : ⌊C*(1+A+C*r^u)*spatialWidth T⌋₊ ≤ M) :
    ∃ w, Path (ω (window 0 M)) x w ∧
      inside (window 0 ⌊C*(1+A+C*r^u)*spatialWidth T⌋₊) x w ∧ score w = seed x ω := by
  obtain ⟨E,a,ha,he⟩ := hd.attained
  let S := window 0 M
  obtain ⟨w,hw,_,hs,_⟩ := ha.insert (hc.sublist (Finset.subset_union_left (s₂ := S)))
  have he' := le_antisymm (hw.le_best.trans (hd.le_seed _)) (he.ge.trans hs)
  have hi := interior hb hx hw (A := A) (by rw [he']; exact hl) hC
  refine ⟨w,?_,hi,he'⟩
  have hi' : inside S x w := by
    apply Range.inside_of_prefix
    rintro a b rfl
    exact mem_window.mpr ((mem_window.mp (hi.cut (u := a))).trans hM)
  have hh := hi'.restrict hw
  rw [hc _ _ Finset.subset_union_right] at hh
  exact hh

theorem contact (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x)
    (hb : Range.Bounded T C u r ω) (hC : 0 ≤ C) (hx : |(d:ℝ)| ≤ spatialWidth T)
    (hl : speed*T-A*beta T ≤ flatLevel 0 ω)
    (hr : speed*T-A*beta T ≤ flatLevel d ω)
    (hδ : |flatIncrement d ω| ≤ δ) (hM : ⌊C*(1+A+C*r^u)*spatialWidth T⌋₊ ≤ M)
    (h : ω (window 0 M) ∉ Coordinates.Cylinder.disjointPaths (prizes d)
      (window 0 ⌊C*(1+A+C*r^u)*spatialWidth T⌋₊) (speed*T-A*beta T) δ) :
    Delay.Contact d (ω (window 0 M)) [] := by
  obtain ⟨w,hw,hw',h₁⟩ := contender hc (hd 0) hb hC (by simpa using (abs_nonneg _).trans hx) hl hM
  obtain ⟨f,hf,hf',h₂⟩ := contender hc (hd _) hb hC hx hr hM
  have hm : (prizes d).maximum (ω (window 0 M)) ≤ max (flatLevel 0 ω) (flatLevel d ω) := by
    apply Ramp.Prices.upper (le_max_of_le_left (Nat.cast_nonneg _))
    rintro i a z ⟨hi,rfl⟩ hp
    rw [zero_add]
    have hu : (score a:ℝ) ≤ flatLevel i ω := Nat.cast_le.mpr (hp.le_best.trans ((hd i).le_seed _))
    rcases hi with rfl|rfl
    · exact le_max_of_le_left hu
    exact le_max_of_le_right hu
  refine ends (w := w) (f := f) ?_ (((hd 0).le_seed _).trans_eq h₁.symm)
    (((hd d).le_seed _).trans_eq h₂.symm)
  by_contra h'
  refine h ⟨0,w,d,f,⟨hw,0,⟨Or.inl rfl,rfl⟩,?_⟩,hw',?_,⟨hf,0,⟨Or.inr rfl,rfl⟩,?_⟩,hf',?_,h'⟩
  · rw [h₁,zero_add]
    apply hm.trans
    exact max_le (le_add_of_nonneg_right ((abs_nonneg _).trans hδ))
      (sub_le_iff_le_add'.mp (abs_le.mp hδ).2)
  · rw [h₁]; exact hl
  · rw [h₂,zero_add]
    apply hm.trans
    refine max_le ?_ (le_add_of_nonneg_right ((abs_nonneg _).trans hδ))
    unfold flatIncrement at hδ
    change flatLevel 0 ω ≤ flatLevel d ω + δ
    linarith only [(abs_le.mp hδ).1]
  rw [h₂]; exact hr

end
end KPZ.Delay.Uniform
