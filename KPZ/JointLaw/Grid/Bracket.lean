module

public import KPZ.JointLaw.Grid.Geometry
public import KPZ.JointLaw.Grid.Stationary
public import KPZ.Bracket.Theorem
public import KPZ.Horizon.Monotone
public import KPZ.Flat.Transfer

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

open KPZDirectedLandscape Intrinsic Geodesics Comparison.Endpoint

variable {x y h c D B Δ : ℝ} {f g F H K U V : Line}

variable {P Q : FieldLaw} {τ θ : Time}

def Ordered (τ : Time) (u p q D : ℝ) (w : Horizon.Source) : Prop :=
  let H := (Horizon.advance τ p D w).1
  let K := TiltLaw.output τ (linearDrift q) (w.1.1,w.2)
  let J := (Horizon.advance τ p D w).2
  Monotone (fun x => K x - H x) ∧
    ∀ x y : ℝ, |x| ≤ u+2 → |y| ≤ u+2 → x ≤ y → K y - K x ≤ J y - J x

def backward (θ : Time) (w : Pair) : Pair := (w.1,Flat.reverse θ w.2)

def backLine (θ : Time) (B : ℝ) (w : Pair) := TiltLaw.advance θ B (backward θ w)

def Confined (θ : Time) (u y B : ℝ) (w : Pair) : Prop :=
  Sandwiched u B (backLine θ B w) (backLine θ (-B) w)
    (fun x => fieldAt w.2 0 θ.val θ.property x y)

theorem backward_law (hp : Normalized σ P) (θ : Time) :
    MeasurePreserving (backward θ) (σ.prod P : Measure Pair) (σ.prod P) :=
  (MeasurePreserving.id _).prod (Flat.reverse_law hp.field θ)

theorem backLine_law (hp : Normalized σ P) (θ : Time) (B : ℝ) :
    MeasurePreserving (backLine θ B) (σ.prod P : Measure Pair) σ :=
  (hp.stationary θ B).comp (backward_law hp θ)

theorem reverse_entry (θ : Time) (F : Passage) (x y : ℝ) :
    fieldAt (Flat.reverse θ F) 0 θ.val θ.property x y =
      fieldAt F 0 θ.val θ.property y x := by
  simp [Flat.reverse,shiftField,Laws.reverseField,Laws.invert,fieldAt]

theorem upper_line (τ : Time) (p D : ℝ) (w : Horizon.Source) :
    TiltLaw.output τ (linearDrift D) ((Horizon.pair p D w.1).2 - linearDrift D,w.2) =
      (Horizon.advance τ p D w).2 := by
  simp [TiltLaw.output,addDrift,Horizon.advance]

theorem ordered (hq : Normalized σ Q) (hs : Flat.Growth σ) (hQ : Reference.Approximation Q)
    (ha : 0 < a) (hb : a ≤ b) :
    ∃ C l : ℝ, 1 ≤ C ∧ 1 ≤ l ∧ ∀ u : ℝ, 1 ≤ u → ∀ τ : Time, τ.val ∈ Icc a b →
      ∀ p q : ℝ, |p| ≤ u → |q| ≤ u → p ≤ q → p < C*(u+2)^l →
        Except ((σ.prod σ).prod Q : Measure Horizon.Source) (C*exp (-u))
          (Ordered τ u p q (C*(u+2)^l)) := by
  obtain ⟨C,l,hC,hl,he⟩ := Bracket.coupled hq ha hb
  obtain ⟨η,hη,hc⟩ := hq.coercivity
  refine ⟨C,l,hC,hl,fun u hu τ ht p q _ hq' hpq hp => ?_⟩
  have hM := Horizon.marginal hq hs hQ hp
  have hf : MeasurePreserving Prod.fst (σ.prod σ : Measure (Line × Line)) σ :=
    measurePreserving_fst
  have h₁ := he (u+2) (by linarith) τ ht hf hM
  have h₂ := h₁.mono (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show -(u+2) ≤ -u by linarith)) (by linarith : 0 ≤ C))
  apply h₂.eventually
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hf.quasiMeasurePreserving.ae hs),
    Measure.quasiMeasurePreserving_snd.ae hq.field.geometry,
    Measure.quasiMeasurePreserving_snd.ae (hq.field.reversal.quasiMeasurePreserving.ae hc)]
    with w hf hg hh hw
  refine ⟨Horizon.monotone hg.planar hh hη hf hpq τ,?_⟩
  intro x y hx hy hxy
  have hk := hw q x y (by linarith) hx hy hxy
  rw [upper_line τ p _ w] at hk
  exact hk

theorem confined (hp : Normalized σ P) (ha : 0 < a) (hb : a ≤ b) :
    ∃ C l : ℝ, 1 ≤ C ∧ 1 ≤ l ∧ ∀ u : ℝ, 1 ≤ u → ∀ θ : Time, θ.val ∈ Icc a b →
      ∀ y : ℝ, |y| ≤ u → Except (σ.prod P : Measure Pair) (C*exp (-u))
        (Confined θ u y (C*(u+2)^l)) := by
  obtain ⟨C,l,hC,hl,he⟩ := Bracket.sandwich hp ha hb
  refine ⟨C,l,hC,hl,fun u hu θ ht y hy => ?_⟩
  have h₁ := (he (u+2) (by linarith) θ ht).pull (backward_law hp θ)
  apply (h₁.mono (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show -(u+2) ≤ -u by linarith)) (by linarith : 0 ≤ C))).imp
  intro w hw x z hx hz hxz
  have hk := hw y x z (by linarith) hx hz hxz
  simp only [backward,reverse_entry,Bracket.inc] at hk
  simp only [backLine,TiltLaw.advance,ContinuousMap.sub_apply,linearDrift_apply,backward]
  constructor <;> linarith only [hk.1,hk.2]

theorem slope_upper {C l : ℝ} (hC : 1 ≤ C) (hl : 1 ≤ l)
    {k : ℕ} (hk : l ≤ k) (hu : 2 ≤ u) (hu' : C ≤ u) :
    u < C*(u+2)^l ∧ C*(u+2)^l+u ≤ u^(k*2+2) := by
  have hv : 1 ≤ u := by linarith
  have hw : 1 ≤ u+2 := by linarith
  have hw' : u+2 ≤ u^2 := by nlinarith
  have hlo : u+2 ≤ (u+2)^l := Real.self_le_rpow_of_one_le hw hl
  have hj : u < C*(u+2)^l :=
    lt_of_lt_of_le (by linarith : u < (u+2)^l) (le_mul_of_one_le_left
      (by linarith) hC)
  have hub : (u+2)^l ≤ (u^2)^k := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le hw hk)
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by linarith) hw' _
  refine ⟨hj,?_⟩
  have he : C*(u+2)^l ≤ u*(u^2)^k :=
    mul_le_mul hu' hub (by linarith) (by linarith)
  calc
    _ ≤ 2*(u*(u^2)^k) := by linarith
    _ ≤ u*(u*(u^2)^k) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = u^(k*2+2) := by rw [mul_comm k,pow_add,pow_mul];ring

theorem prepared (hq : Normalized σ Q) (hp : Normalized σ P) (hs : Flat.Growth σ)
    (hQ : Reference.Approximation Q) (ha : 0 < a) (hb : a ≤ b) :
    ∃ k : ℕ, ∀ᶠ u : ℝ in atTop, ∃ D B : ℝ, u < D ∧ D+u ≤ u^k ∧ B+u ≤ u^k ∧
      (∀ τ : Time, τ.val ∈ Icc a b → ∀ p q : ℝ, |p| ≤ u → |q| ≤ u → p ≤ q →
        Except ((σ.prod σ).prod Q : Measure Horizon.Source) (u*exp (-u))
          (Ordered τ u p q D)) ∧
      (∀ θ : Time, θ.val ∈ Icc a b → ∀ y : ℝ, |y| ≤ u →
        Except (σ.prod P : Measure Pair) (u*exp (-u)) (Confined θ u y B)) := by
  obtain ⟨C,l,hC,hl,h₁⟩ := ordered hq hs hQ ha hb
  obtain ⟨C',l',hC',hl',h₂⟩ := confined hp ha hb
  obtain ⟨k,hk⟩ := exists_nat_ge (max l l')
  refine ⟨k*2+2,?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop C,eventually_ge_atTop C']
    with u hu h₁' h₂'
  have hd := slope_upper hC hl (le_trans (le_max_left _ _) hk) hu h₁'
  have hb := slope_upper hC' hl' (le_trans (le_max_right _ _) hk) hu h₂'
  refine ⟨_,_,hd.1,hd.2,hb.2,fun τ ht p q hp hq hpq => ?_,fun θ ht y hy => ?_⟩
  · exact (h₁ u (by linarith) τ ht p q hp hq hpq
      ((abs_le.mp hp).2.trans_lt hd.1)).mono (mul_le_mul_of_nonneg_right h₁' (exp_pos _).le)
  exact (h₂ u (by linarith) θ ht y hy).mono (mul_le_mul_of_nonneg_right h₂' (exp_pos _).le)

end
end KPZ.JointLaw.Branch
