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

def Concentration (t : ℝ≥0) (A p : ℝ) : Prop :=
  ∀ u : ℝ, 1 ≤ u → ∀ x : ℤ, |(x:ℝ)| ≤ t/2 →
    (clocks t).real {ω | A*u^p*unitCost t x < |Q0 t 0 x ω-B t x|} ≤ 10*exp (-u)

def Controlled (t : ℝ≥0) (x y : ℤ) (E : ℝ) (ω : Slice) : Prop :=
  passageScore x y ω ≠ ⊥ ∧ |Q0 t x y ω - B t (y-x)| ≤ E*unitCost t (y-x)

def EveryPair (t : ℝ≥0) (D E : ℝ) (ω : Slice) : Prop :=
  ∀ x y : ℤ, |(x:ℝ)| ≤ D*spatialWidth t → |(y:ℝ)| ≤ D*spatialWidth t →
    |(y:ℝ)-x| ≤ t/2 → Controlled t x y E ω

theorem measurable_everyPair (t : ℝ≥0) (D E : ℝ) :
    MeasurableSet {ω | EveryPair t D E ω} := by
  simp only [EveryPair,Controlled,Set.ofPred_forall,Set.ofPred_and]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      (measurable_unreachable _ _).compl.inter (measurableSet_le
        (continuous_abs.measurable.comp ((measurable_Q0 _ _ _).sub measurable_const))
        measurable_const)

private theorem corner_error (hC : 1 ≤ C) (hE : 1 ≤ E) (h : Controlled t a b E ω)
    (hB : |B t (b-a) - B t (y-x)| ≤ C*beta t) :
    |Q0 t a b ω - B t (y-x)| ≤ (2*C+1)*E*unitCost t (y-x) := by
  have h₁ := unit_compare hC ((le_abs_self _).trans hB)
  have hh := (abs_sub_le _ _ _).trans (add_le_add h.2 hB)
  have h₂ : beta t ≤ E*unitCost t (y-x) :=
    (beta_unit _ _).trans (le_mul_of_one_le_left (unit_pos _ _).le hE)
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hE),
    mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hC)]

def Points (M : Mesh t D C) : Box := M.I.biUnion (corners M.m)

private theorem corners_singleton {i z : ℤ} {m : ℕ} (hm : m = 1) (hx : z ∈ cell m i) :
    z ∈ corners m i := by
  rw [hm,cell,Finset.mem_Ico] at hx
  simp [hm,corners,show z = i by omega]

theorem Mesh.interpolate (M : Mesh t D C) (hC : 1 ≤ C) (hA : 1 ≤ A) (hE : 1 ≤ E)
    (ht : 0 < t) (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x)
    (hw : ConeAccurate t 1 (1/2) u ω)
    (hs : ∀ i ∈ M.I, SmallOn (fun a b => Q0 t a b ω) (cell M.m i) (A*E*beta t))
    (hp : ∀ x ∈ Points M, ∀ y ∈ Points M, |(y:ℝ)-x| ≤ t/2 → Controlled t x y E ω) :
    EveryPair t D ((2*C+1+4*A)*E) ω := by
  intro x y hx hy hxy
  obtain ⟨i,hi,hxi⟩ := M.cover _ hx
  obtain ⟨j,hj,hyj⟩ := M.cover _ hy
  rcases M.localize with h|⟨hg,hb⟩
  · obtain ⟨hr,he⟩ := hp x (Finset.mem_biUnion.mpr ⟨i,hi,corners_singleton h hxi⟩)
      y (Finset.mem_biUnion.mpr ⟨j,hj,corners_singleton h hyj⟩) hxy
    exact ⟨hr,he.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
      (zero_le_one.trans hE) (by linarith)) (unit_pos _ _).le)⟩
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
    (d := B t (y-x)) (e := (2*C+1)*E*unitCost t (y-x))
  apply le_trans (hz ?_)
  · linarith only [mul_le_mul_of_nonneg_left (beta_unit t (y-x))
      (mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans hE))]
  intro a ha b hb'
  have ha' := corners_subset M.pos i ha
  have hb'' := corners_subset M.pos j hb'
  have hv : |(b:ℝ)-a| ≤ t/2 := by
    linarith only [hg i hi _ ha',hg j hj _ hb'',abs_sub (b:ℝ) a]
  exact corner_error hC hE (hp a (Finset.mem_biUnion.mpr ⟨i,hi,ha⟩)
    b (Finset.mem_biUnion.mpr ⟨j,hj,hb'⟩) hv) (hb i hi j hj x hxi y hyj a ha' b hb'')

end
end KPZ.Centered
