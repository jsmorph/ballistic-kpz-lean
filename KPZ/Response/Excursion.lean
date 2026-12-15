module

public import KPZ.Response.SiteTails
public import KPZ.Response.Restricted

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

def visits (x : ℤ) (w : List Move) (y : ℤ) : Prop :=
  ∃ r s, w = r ++ s ∧ endpoint x r = y

variable {x y z : ℤ} {a : Move} {u v w : List Move} {A : Box}

theorem visits.start (x : ℤ) (w : List Move) : visits x w x := ⟨[],w,rfl,rfl⟩

theorem visits.finish (x : ℤ) (w : List Move) : visits x w (endpoint x w) :=
  ⟨w,[],(List.append_nil _).symm,rfl⟩

theorem visits.append (h : visits x (u++v) y) :
    visits x u y ∨ visits (endpoint x u) v y := by
  obtain ⟨r,s,he,hy⟩ := h
  rcases List.append_eq_append_iff.mp he with ⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩
  · exact Or.inr ⟨t,s,rfl,(endpoint_append _ _ _).symm.trans hy⟩
  · exact Or.inl ⟨r,t,rfl,hy⟩

theorem visits.cons (h : visits (a.dest x) w y) : visits x (a::w) y := by
  obtain ⟨r,s,rfl,hy⟩ := h
  exact ⟨a::r,s,rfl,hy⟩

theorem visits.cons_iff : visits x (a::w) y ↔ x = y ∨ visits (a.dest x) w y := by
  constructor
  · rintro ⟨_|⟨b,r⟩,s,he,hy⟩
    · exact Or.inl hy
    rw [List.cons_append,List.cons.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact Or.inr ⟨r,s,rfl,hy⟩
  · rintro (rfl|h)
    · exact visits.start _ _
    exact h.cons

theorem visits.mem (h : visits x w y) (hi : inside A x w) : y ∈ A := by
  obtain ⟨r,s,rfl,rfl⟩ := h
  exact hi.cut

theorem inside.of_visits (h : ∀ y, visits x w y → y ∈ A) : inside A x w := by
  induction w generalizing x with
  | nil => exact h x (visits.start _ _)
  | cons a w ih => exact ⟨h x (visits.start _ _), ih fun _ hy => h _ hy.cons⟩

theorem inside.append (hi : inside A x (u++v)) : inside A x u ∧ inside A (endpoint x u) v := by
  induction u generalizing x with
  | nil => exact ⟨(visits.start _ _).mem hi,hi⟩
  | cons a u ih =>
    rw [List.cons_append,inside] at hi
    exact ⟨⟨hi.1,(ih hi.2).1⟩,(ih hi.2).2⟩

theorem visits.length (h : visits x w y) : |(y:ℝ)-x| + score w ≤ w.length := by
  obtain ⟨r,s,rfl,rfl⟩ := h
  have h₁ := length_displacement (w := r) (x := x) rfl rfl
  have h₂ := length_displacement (w := s) (x := endpoint x r) rfl rfl
  rw [score_append,List.length_append,Nat.cast_add,Nat.cast_add]
  linarith [abs_nonneg ((endpoint (endpoint x r) s : ℝ) - endpoint x r)]

theorem visits.farthest (x : ℤ) (w : List Move) :
    ∃ y, visits x w y ∧ ∀ z, visits x w z → z.natAbs ≤ y.natAbs := by
  induction w generalizing x with
  | nil =>
    refine ⟨x,visits.start _ _,?_⟩
    rintro z ⟨r,s,he,hy⟩
    simp only [eq_comm,List.append_eq_nil_iff] at he
    obtain ⟨rfl,rfl⟩ := he
    exact Nat.le_of_eq (congrArg Int.natAbs hy.symm)
  | cons a w ih =>
    obtain ⟨y,hy,hm⟩ := ih (a.dest x)
    rcases le_total x.natAbs y.natAbs with h|h
    · refine ⟨y,hy.cons,?_⟩
      intro z hz
      rcases visits.cons_iff.mp hz with rfl|hz
      · exact h
      exact hm _ hz
    · refine ⟨x,visits.start _ _,?_⟩
      intro z hz
      rcases visits.cons_iff.mp hz with rfl|hz
      · exact le_rfl
      exact (hm _ hz).trans h

/-- The score pays for displacement to any visited site. -/
def ExcursionBound (t : ℝ≥0) (c b : ℝ) (R : ℕ) (ω : Slice) : Prop :=
  ∀ B x w y, Path (ω B) x w → inside (window 0 R) x w → visits x w y →
    score w + costSlope t c * |(y:ℝ)-x| ≤ speed*t + b*beta t

theorem excursionBound_measurable (t : ℝ≥0) (c b : ℝ) (R : ℕ) :
    MeasurableSet {ω | ExcursionBound t c b R ω} := by
  unfold ExcursionBound
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun B => ?_
  let E := {r : History | ∀ x w y, Path r x w → inside (window 0 R) x w → visits x w y →
    score w + costSlope t c * |(y:ℝ)-x| ≤ speed*t + b*beta t}
  exact (show MeasurableSet E from MeasurableSet.of_discrete).preimage (measurable_pi_apply B)

variable {t : ℝ≥0} {b c : ℝ} {R : ℕ}

theorem ExcursionBound.mono {ω : Slice} {a : ℝ} (h : ExcursionBound t c a R ω) (hab : a ≤ b) :
    ExcursionBound t c b R ω := fun B x w y hp hi hy =>
  (h B x w y hp hi hy).trans (add_le_add_right (mul_le_mul_of_nonneg_right hab
    (beta_pos _).le) _)

theorem ExcursionBound.join {a d : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hs : (a+d) * beta t ≤ b * beta (t+t)) {ω η : Slice}
    (hω : ∀ x, FiniteDepth ω x) (hη : ∀ x, FiniteDepth η x)
    (hw₁ : GoodWindow t c d R ω) (hw₂ : GoodWindow t c d R η)
    (he₁ : ExcursionBound t c a R ω) (he₂ : ExcursionBound t c a R η) :
    ExcursionBound (t+t) c b R (KPZ.join (ω,η)) := by
  intro B x w y hp hi hy
  obtain ⟨u,v,rfl,hp₁,hp₂⟩ := Path.split (r := ω B) (s := η B) hp
  obtain ⟨hi₁,hi₂⟩ := hi.append
  have h₁ := (hw₁ x ((visits.start _ _).mem hi₁)).path (hω x) hp₁
  have h₂ := (hw₂ _ hi₁.endpoint_mem).path (hη _) hp₂
  have hk := costSlope_pos ht hc
  rw [score_append,Nat.cast_add,NNReal.coe_add]
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (costSlope_antitone ht (le_add_of_nonneg_right ht.le) hc.le) (abs_nonneg _)) _)
  rcases hy.append with hu|hv
  · have he := he₁ B x u y hp₁ hi₁ hu
    have hv := mul_nonneg hk.le
      (abs_nonneg ((endpoint (endpoint x u) v:ℝ) - endpoint x u))
    linarith
  · have he := he₂ B _ v y hp₂ hi₂ hv
    have hΔ := mul_le_mul_of_nonneg_left (abs_sub_le (y:ℝ) (endpoint x u) (x:ℝ)) hk.le
    linarith

theorem ExcursionBound.of_length (ht : 1 ≤ t) (hc : 0 ≤ c) (hc' : 9*c ≤ 1) (hb : 0 ≤ b)
    {ω : Slice} (h : ∀ x ∈ window 0 R, ∀ B w, Path (ω B) x w → (w.length:ℝ) ≤ b) :
    ExcursionBound t c b R ω := by
  intro B x w y hp hi hy
  have hh := h x ((visits.start _ _).mem hi) B w hp
  have hs := mul_le_of_le_one_left (abs_nonneg ((y:ℝ)-x)) ((costSlope_le ht hc).trans hc')
  have hv := mul_nonneg speed_pos.le t.coe_nonneg
  linarith [hy.length,le_mul_of_one_le_right hb (beta_one_le t)]

end Response

end
end KPZ
