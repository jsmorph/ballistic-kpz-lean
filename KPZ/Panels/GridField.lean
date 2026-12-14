module

public import KPZ.Panels.Grid

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction KPZ.Lattice Hull

def scalePoint (T : ℕ) (z : Point) : Point := (z.1*T,z.2*T)

def gridBox (c : Setup) (R T : ℕ) (z : Point) :=
  c.around (scalePoint T z) ((R+3)*T)

def gridMiss (c : Setup) (P R T : ℕ) (κ K ξ : ℝ) (z : Point) (ω : Inputs) :=
  Lower.fails c P κ K (ξ*T) (gridBox c R T z) ω

variable {c : Setup} {J P R T D : ℕ} {U : Ultrafilter ℕ} {C : ℕ → Setup}
  {κ K ξ p δ : ℝ}

theorem scale_distance (T : ℕ) (z x : Point) :
    distance (scalePoint T z) (scalePoint T x) = distance z x * T := by
  simp only [distance,scalePoint,← sub_mul,Int.natAbs_mul,Int.natAbs_natCast,
    max_mul_of_nonneg _ _ (Nat.zero_le T)]

theorem grid_disjoint (c : Setup) (ht : Lower.pad P ≤ T) {x y : Point}
    (h : 2*(R+4) < distance x y) :
    Disjoint (Lower.region c P (gridBox c R T x)) (Lower.region c P (gridBox c R T y)) := by
  apply Lower.region_disjoint
  intro u hu v hv
  by_contra! he
  change distance (scalePoint T x) (c.tile u) ≤ (R+3)*T at hu
  change distance (scalePoint T y) (c.tile v) ≤ (R+3)*T at hv
  rw [distance_symm] at hv
  have hd := distance_add (distance_add hu he) hv
  rw [scale_distance] at hd
  have ht' : 0 < T := by unfold Lower.pad at ht; omega
  have hh := Nat.mul_lt_mul_of_pos_right h ht'
  linarith only [hh,hd,ht]

theorem gridMiss_measurable (c : Setup) (P R T : ℕ) (κ K ξ : ℝ) (z : Point) :
    MeasurableSet {ω | gridMiss c P R T κ K ξ z ω} :=
  measurableSet_setOfPred.mpr (Lower.fails_measurable _ _ _ _ _ _)

theorem gridMiss_range (c : Setup) (hs : Spacing J P) (ht : Lower.pad P ≤ T)
    (R : ℕ) (κ K ξ : ℝ) :
    RangeBound (inputs c.Λ) (fun x ω => bit (gridMiss c P R T κ K ξ x ω)) (2*(R+4)) :=
  bit_range (gridMiss_measurable _ _ _ _ _ _ _)
    (fun x => Lower.fails_uses c hs κ K _ (gridBox c R T x))
    (fun _ _ => grid_disjoint c ht) _

theorem grid_tendsto (D : ℕ) (hT : 0 < T) :
    Tendsto (fun N => gridLength D N T) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (n*T)] with N hN
  exact ((Nat.le_div_iff_mul_le hT).mpr hN).trans (gridLength_large D N T)

theorem OnEvents.reindex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : ℕ → Ω → Prop} {g : ℕ → ℕ} (h : OnEvents μ P) (hg : Tendsto g atTop atTop) :
    OnEvents μ (fun i => P (g i)) := by
  obtain ⟨E,hm,he,h⟩ := h
  refine ⟨fun i => E (g i),fun _ => hm _,?_,fun _ => h _⟩
  filter_upwards [he] with ω hω using hg.eventually hω

theorem bit_tours {F : Point → Inputs → Prop} {Λ : ℕ}
    (hm : ∀ i, MeasurableSet {ω | F i ω})
    (hr : RangeBound (inputs Λ) (fun x ω => bit (F x ω)) R)
    (hp : ∀ i, (inputs Λ).real {ω | F i ω} ≤ p)
    (hδ : 0 < δ) (hd : 48*((R:ℝ)+1)^2 * Real.sqrt p ≤ δ/2) :
    OnEvents (inputs Λ) (fun L ω => ∀ S, Tour 0 L S →
      ∑ x ∈ S, bit (F x ω) ≤ δ*(L+1)) := by
  apply OnEvents.of_ae
  · intro L
    apply measurableSet_setOfPred.mpr
    exact Measurable.forall fun S => Measurable.forall fun _ =>
      measurableSet_setOfPred.mp (measurableSet_le
        (Finset.measurable_fun_sum S fun x _ => bit_measurable (hm x)) measurable_const)
  filter_upwards [bit_lists hm hr hp (half_pos hδ) 0 1] with ω hω
  filter_upwards [hω] with L hL
  intro S hS
  apply (tour_best hS (fun x => bit_nonneg (F x ω))).trans
  apply hL.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Nat.cast_one,mul_one]
  linarith only [hd]

theorem gridPoint_inj (c : Setup) (X : ℤ → ℤ) (T : ℕ) :
    Function.Injective (gridPoint c X T) := by
  intro i j hij
  exact Int.ofNat_injective (congrArg Prod.fst hij)

theorem grid_misses (hs : Spacing J P) (hK : Supports (U:Filter ℕ) C P κ K)
    (R D : ℕ) (hξ : 0 < ξ) (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ),
      OnEvents (inputs (C n).Λ) (fun N ω => ∀ X,
        (atRow (C n) X 0).natAbs ≤ N → variation (C n) X N ≤ D*N →
          T*∑ i ∈ Finset.range (blocks N T),
            bit (gridMiss (C n) P R T κ K ξ (gridPoint (C n) X T i) ω) ≤ δ*N) := by
  let r := 2*(R+4)
  let u := δ / (2*(D+6))
  let p := (u/2 / (48*((r:ℝ)+1)^2))^2
  have hu : 0 < u := by unfold u; positivity
  have hp : 0 < p := by unfold p; positivity
  have he : 48*((r:ℝ)+1)^2 * Real.sqrt p ≤ u/2 := by
    rw [show Real.sqrt p = u/2 / (48*((r:ℝ)+1)^2) from Real.sqrt_sq (by positivity)]
    exact (mul_div_cancel₀ _ (by positivity)).le
  filter_upwards [Lower.two_signs hs hK (R+3) hξ hp,eventually_ge_atTop (Lower.pad P)]
    with T ht ht'
  have ht₀ : 0 < T := by unfold Lower.pad at ht'; omega
  filter_upwards [ht] with n hn
  have hm := gridMiss_measurable (C n) P R T κ K ξ
  have hr := gridMiss_range (C n) hs ht' R κ K ξ
  have hx := bit_tours hm hr (fun x => hn (scalePoint T x) _ (Set.Subset.rfl)) hu he
  apply (hx.reindex (grid_tendsto D ht₀)).eventual_mono
  filter_upwards [eventually_ge_atTop T] with N hN
  intro ω hω X hb hv
  have hz := hω _ (grid_tour ht₀ hb hv)
  rw [Finset.sum_image (gridPoint_inj _ _ _).injOn] at hz
  have h₁ : ((gridLength D N T:ℝ)+1)*T ≤ 2*(D+6)*N := by
    exact_mod_cast gridLength_bound hN D
  have h₂ : u*(2*(D+6)) = δ := div_mul_cancel₀ _ (by positivity)
  apply (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg T)).trans
  linarith only [mul_le_mul_of_nonneg_left h₁ hu.le,
    congrArg (fun y : ℝ => y*N) h₂]

end
end KPZ.Panels
