module

public import KPZ.Centered.Mesh
public import KPZ.Fields.TileProbability

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

variable {t : ℝ≥0} {a b x y : ℤ} {A C D E u : ℝ} {ω : Slice}

def unitCost (t : ℝ≥0) (x : ℤ) := √(beta t * (B t x+beta t))

theorem unit_sq (t : ℝ≥0) (x : ℤ) : unitCost t x ^ 2 = beta t * (B t x+beta t) :=
  sq_sqrt (mul_nonneg (beta_pos t).le (add_nonneg (B_nonneg t x) (beta_pos t).le))

theorem beta_unit (t : ℝ≥0) (x : ℤ) : beta t ≤ unitCost t x := by
  apply le_sqrt_of_sq_le
  nlinarith only [mul_nonneg (beta_pos t).le (B_nonneg t x)]

theorem unit_pos (t : ℝ≥0) (x : ℤ) : 0 < unitCost t x :=
  (beta_pos t).trans_le (beta_unit _ _)

theorem unit_compare (hC : 1 ≤ C) (h : B t a - B t x ≤ C*beta t) :
    unitCost t a ≤ (C+1)*unitCost t x := by
  have hb := beta_pos t
  have hp := unit_pos t x
  have hc := zero_lt_one.trans_le hC
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,unit_sq,unit_sq]
  calc
    _ ≤ beta t*(B t x+beta t)+C*beta t^2 := by
      linarith only [mul_le_mul_of_nonneg_left h hb.le]
    _ ≤ (C+1)*(beta t*(B t x+beta t)) := by
      linarith only [mul_nonneg (mul_pos hc hb).le (B_nonneg t x)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hb.le
      (add_nonneg (B_nonneg _ _) hb.le))

structure Admissible (t : ℝ≥0) (W : ℤ → ℝ) : Prop where
  lower : ∀ x, beta t ≤ W x
  compare : ∀ {a x : ℤ} {C : ℝ}, 1 ≤ C → B t a - B t x ≤ C*beta t →
    W a ≤ (C+1)*W x

variable {W : ℤ → ℝ}

theorem Admissible.pos (hW : Admissible t W) (x : ℤ) : 0 < W x :=
  (beta_pos t).trans_le (hW.lower x)

theorem unit_admissible (t : ℝ≥0) : Admissible t (unitCost t) :=
  ⟨beta_unit t,fun hC h => unit_compare hC h⟩

def Concentration (t : ℝ≥0) (A p : ℝ) (W : ℤ → ℝ := unitCost t) : Prop :=
  ∀ u : ℝ, 1 ≤ u → ∀ x : ℤ, |(x:ℝ)| ≤ t/2 →
    (clocks t).real {ω | A*u^p*W x < |Q0 t 0 x ω-B t x|} ≤ 10*exp (-u)

def Controlled (t : ℝ≥0) (x y : ℤ) (E : ℝ) (ω : Slice) (W : ℤ → ℝ := unitCost t) : Prop :=
  passageScore x y ω ≠ ⊥ ∧ |Q0 t x y ω - B t (y-x)| ≤ E*W (y-x)

def EveryPair (t : ℝ≥0) (D E : ℝ) (ω : Slice) (W : ℤ → ℝ := unitCost t) : Prop :=
  ∀ x y : ℤ, |(x:ℝ)| ≤ D*spatialWidth t → |(y:ℝ)| ≤ D*spatialWidth t →
    |(y:ℝ)-x| ≤ t/2 → Controlled t x y E ω W

def strongCost (t : ℝ≥0) (ξ : ℝ) (x : ℤ) := beta t*(1+B t x/beta t)^ξ

def StrongPair (t : ℝ≥0) (D E ξ : ℝ) (ω : Slice) : Prop :=
  EveryPair t D E ω (strongCost t ξ)

theorem measurable_everyPair (t : ℝ≥0) (D E : ℝ) (W : ℤ → ℝ := unitCost t) :
    MeasurableSet {ω | EveryPair t D E ω W} := by
  simp only [EveryPair,Controlled,Set.ofPred_forall,Set.ofPred_and]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      (measurable_unreachable _ _).compl.inter (measurableSet_le
        (continuous_abs.measurable.comp ((measurable_Q0 _ _ _).sub measurable_const))
        measurable_const)

private theorem corner_error (hW : Admissible t W) (hC : 1 ≤ C) (hE : 1 ≤ E) (h : Controlled t a b E ω W)
    (hB : |B t (b-a) - B t (y-x)| ≤ C*beta t) :
    |Q0 t a b ω - B t (y-x)| ≤ (2*C+1)*E*W (y-x) := by
  have h₁ := hW.compare hC ((le_abs_self _).trans hB)
  have hh := (abs_sub_le _ _ _).trans (add_le_add h.2 hB)
  have h₂ : beta t ≤ E*W (y-x) :=
    (hW.lower _).trans (le_mul_of_one_le_left (hW.pos _).le hE)
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hE),
    mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hC)]

def Points (M : Mesh t D C) : Box := M.I.biUnion (corners M.m)

private theorem corners_singleton {i z : ℤ} {m : ℕ} (hm : m = 1) (hx : z ∈ cell m i) :
    z ∈ corners m i := by
  rw [hm,cell,Finset.mem_Ico] at hx
  simp [hm,corners,show z = i by omega]

theorem Mesh.interpolate (M : Mesh t D C) (hW : Admissible t W) (hC : 1 ≤ C) (hA : 1 ≤ A) (hE : 1 ≤ E)
    (ht : 0 < t) (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x)
    (hw : ConeAccurate t 1 (1/2) u ω)
    (hs : ∀ i ∈ M.I, SmallOn (fun a b => Q0 t a b ω) (cell M.m i) (A*E*beta t))
    (hp : ∀ x ∈ Points M, ∀ y ∈ Points M, |(y:ℝ)-x| ≤ t/2 → Controlled t x y E ω W) :
    EveryPair t D ((2*C+1+4*A)*E) ω W := by
  intro x y hx hy hxy
  obtain ⟨i,hi,hxi⟩ := M.cover _ hx
  obtain ⟨j,hj,hyj⟩ := M.cover _ hy
  rcases M.localize with h|⟨hg,hb⟩
  · obtain ⟨hr,he⟩ := hp x (Finset.mem_biUnion.mpr ⟨i,hi,corners_singleton h hxi⟩)
      y (Finset.mem_biUnion.mpr ⟨j,hj,corners_singleton h hyj⟩) hxy
    exact ⟨hr,he.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
      (zero_le_one.trans hE) (by linarith)) (hW.pos _).le)⟩
  have hr (a b : ℤ) (ha : |(a:ℝ)| ≤ t/4) (hb : |(b:ℝ)| ≤ t/4) :
      passageScore a b ω ≠ ⊥ := by
    have ht' := NNReal.coe_pos.mpr ht
    exact (AccuratePair.iff.mp (hw a b (by linarith)
      (by rw [abs_div,abs_of_pos ht',div_le_iff₀ ht'];linarith [abs_sub (b:ℝ) a]))).1
  have h₀ (a : ℤ) (ha : a ∈ cell M.m i ∪ cell M.m j) : |(a:ℝ)| ≤ t/4 :=
    (Finset.mem_union.mp ha).elim (hg i hi a) (hg j hj a)
  have hm := Q0_monge_on (t := t) hc hd
    (fun a ha b hb => hr a b (h₀ a ha) (h₀ b hb))
  refine ⟨hr _ _ (hg i hi _ hxi) (hg j hj _ hyj),?_⟩
  have hz := hm.rectangle (hs i hi) (hs j hj) hxi hyj
    (d := B t (y-x)) (e := (2*C+1)*E*W (y-x))
  apply le_trans (hz ?_)
  · linarith only [mul_le_mul_of_nonneg_left (hW.lower (y-x))
      (mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans hE))]
  intro a ha b hb'
  have ha' := corners_subset M.pos i ha
  have hb'' := corners_subset M.pos j hb'
  have hv : |(b:ℝ)-a| ≤ t/2 := by
    linarith only [hg i hi _ ha',hg j hj _ hb'',abs_sub (b:ℝ) a]
  exact corner_error hW hC hE (hp a (Finset.mem_biUnion.mpr ⟨i,hi,ha⟩)
    b (Finset.mem_biUnion.mpr ⟨j,hj,hb'⟩) hv) (hb i hi j hj x hxi y hyj a ha' b hb'')


theorem strong_admissible (t : ℝ≥0) {ξ : ℝ} (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    Admissible t (strongCost t ξ) := by
  have hb := beta_pos t
  have hp (x : ℤ) : 1 ≤ 1 + B t x/beta t :=
    le_add_of_nonneg_right (div_nonneg (B_nonneg _ _) hb.le)
  constructor
  · exact fun x => le_mul_of_one_le_right hb.le (one_le_rpow (hp x) hξ)
  intro a x C hC he
  have h₁ : B t a/beta t - B t x/beta t ≤ C := by
    rw [← sub_div,div_le_iff₀ hb]
    exact he
  have h₂ : 1+B t a/beta t ≤ (C+1)*(1+B t x/beta t) := by
    linarith only [h₁,le_mul_of_one_le_right (zero_le_one.trans hC) (hp x)]
  have h₃ := rpow_le_rpow (zero_le_one.trans (hp a)) h₂ hξ
  rw [mul_rpow (by linarith : 0 ≤ C+1) (zero_le_one.trans (hp x))] at h₃
  rw [strongCost,strongCost,mul_left_comm (C+1)]
  exact mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_right
    (rpow_le_self_of_one_le (by linarith) hξ') (rpow_nonneg (zero_le_one.trans (hp x)) _))) hb.le

theorem measurable_strongPair (t : ℝ≥0) (D E ξ : ℝ) :
    MeasurableSet {ω | StrongPair t D E ξ ω} :=
  measurable_everyPair t D E (strongCost t ξ)

end
end KPZ.Centered
