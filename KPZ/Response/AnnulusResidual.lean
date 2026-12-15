module

public import KPZ.Response.AnnulusCharge

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open scoped ENNReal
open Truncation Marks

variable {n N : ℝ≥0} {e : Experiment} {x : ℤ} {y : Input} {a D L gap : ℝ} {p : Slices}
    {g : Ratio} {b m : ℕ} {η : ℝ} {d : Constants g b η} {r : ℕ → ℝ≥0} {A : ℝ}

theorem visible (hn : 8 ≤ (n:ℝ)) (he : e.Admissible ⌊(n:ℝ)^2⌋₊ gap) (hgap : 0 < gap)
    (hp : Marked p) (hD : 0 ≤ D) (hL : 4+3*D ≤ L) (h : p ∉ exception n x D)
    (hx : 0 < e.combined x p) :
    x ∈ sites n ∧ e.Near x p L ∧ ENNReal.ofReal (e.combined x p) ≤ ENNReal.ofReal (6*L^2) := by
  have h₀ : p.1 ∉ longStart n x := fun h' => h (.inl h')
  have hi : x ∈ sites n := by
    by_contra hi
    obtain ⟨hx',hy⟩ := absent hn he.supported hi h₀
    simp [Experiment.combined,hx',hy] at hx
  have hs : p.2 ∉ badSlope n D := fun h' => h (.inr ⟨hi,h'⟩)
  obtain ⟨hg,hh⟩ := good_gradient hn he.supported hi hD h₀ hs
  obtain ⟨ht,hl,hr⟩ := Experiment.near hg hp hx
  refine ⟨hi,⟨ht,hl.trans (by linarith),hr.trans (by linarith)⟩,?_⟩
  have hu := Experiment.discarded_zero hn he.supported hp hD hL h
  have heq : e.combined x p = e.clipped n L x p := by
    unfold Experiment.combined Experiment.clipped
    unfold Experiment.discarded at hu
    linarith only [hu]
  rw [heq]
  exact (le_tsum (f := fun z => ENNReal.ofReal (e.clipped n L z p)) x).trans
    (Experiment.clipped_sum (he.separated hgap) (by linarith) hp n)

namespace Grid

def cells (n N : ℝ≥0) (r : ℕ → ℝ≥0) (m : ℕ) : Finset Tile :=
  (Finset.Icc ⌈(r (3*m+1):ℝ)⌉ ⌊(N:ℝ)⌋) ×ˢ sites n

theorem cells_inTime (n N : ℝ≥0) (r : ℕ → ℝ≥0) (m : ℕ) :
    InTime N r m (cells n N r m) := by
  intro z hz
  simpa [cells,Int.ceil_le,Int.le_floor] using (Finset.mem_product.mp hz).1

variable (I : Grid d r m N)

def unpaid (e : Experiment) (n : ℝ≥0) (L : ℝ) :=
  residual e N (cells n N r m) (I.detected e.A e.B) (ENNReal.ofReal (6*L^2))

theorem unpaid_measurable (e : Experiment) (n : ℝ≥0) (L : ℝ) (x : ℤ) :
    Measurable (Function.uncurry (I.unpaid e n L x)) :=
  residual_measurable _ _ _ (I.detected_measurable _ _) _ _

theorem unpaid_pos (hu : I.unpaid e n L x y a ≠ 0) :
    0 < e.combined x (split N a y) := by
  unfold unpaid residual at hu
  exact ENNReal.ofReal_pos.mp (lt_of_le_of_ne zero_le
    (fun h => hu (tsub_eq_zero_of_le (h.symm.le.trans zero_le))))

theorem no_residual (hb : 1 < b) (hm : 0 < m) (hg : Scales g r m A L)
    (hn : 8 ≤ (n:ℝ)) (he : e.Admissible ⌊(n:ℝ)^2⌋₊ gap) (hgap : 0 < gap)
    (hD : 0 ≤ D) (hL : 4+3*D ≤ L) (ha : a ∈ Set.Ioc (0:ℝ) N)
    (h₀ : (r (3*m+1):ℝ) ≤ ⌊a⌋) (hy : Sampled I.base y) (hu : Sampled (I.enlarged a) y)
    (hp : Marked (split N a y)) (hx : split N a y ∉ exception n x D)
    (hG : Global (I.enlarged a) N ⌊(n:ℝ)^2⌋₊ A y) (ht : y ∈ I.typical (⌊a⌋,x)) :
    I.unpaid e n L x y a = 0 := by
  by_contra h
  obtain ⟨hz,hv,hw⟩ := visible hn he hgap hp hD hL hx (I.unpaid_pos h)
  have ho := hu.observe (I.subset a I.first) (Band.subset_cuts _ (Set.mem_insert _ _))
    (I.subset a I.last) ha.1.le ha.2 he hv
  have hd := I.detects hb hm hg h₀ (Int.floor_le _) (Int.lt_floor_add_one _).le ha.2
    hy hu.toSound hG ht ho
  have hc : (⌊a⌋,x) ∈ cells n N r m :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨Int.ceil_le.mpr h₀,Int.floor_mono ha.2⟩,hz⟩
  exact h (tsub_eq_zero_of_le (hw.trans (le_charge hc hd _)))

theorem unpaid_mass (hb : 1 < b) (hm : 0 < m) (hg : Scales g r m A L)
    (hn : 8 ≤ (n:ℝ)) (he : e.Admissible ⌊(n:ℝ)^2⌋₊ gap) (hgap : 0 < gap)
    (hD : 0 ≤ D) (hL : 4+3*D ≤ L) (ha : a ∈ Set.Ioc (0:ℝ) N)
    {u v : ℝ}
    (hx : (cutsLaw N a).real (exception n x D) ≤ u)
    (hlate : (r (3*m+1):ℝ)+1 < a)
    (hG : Except law v (Global (I.enlarged a) N ⌊(n:ℝ)^2⌋₊ A))
    (ht : 2*exp (-η*m) ≤ v) :
    law.real {y | I.unpaid e n L x y a ≠ 0} ≤
      u + if x ∈ sites n then 2*v else 0 := by
  have hl := split_law N ha
  have hp := hl.quasiMeasurePreserving.ae (marked_at N a)
  have hu : law.real (split N a ⁻¹' exception n x D) ≤ u := by
    rw [hl.measureReal_preimage (exception_measurable _ _ _).nullMeasurableSet]
    exact hx
  by_cases hz : x ∈ sites n
  · rw [ite_eq_left hz]
    have hi : (r (3*m+1):ℝ) ≤ ⌊a⌋ := by linarith [Int.lt_floor_add_one a]
    let B := {y | ¬Global (I.enlarged a) N ⌊(n:ℝ)^2⌋₊ A y}
    have hB : law.real (B ∪ (I.typical (⌊a⌋,x))ᶜ) ≤ 2*v := by
      rw [two_mul]
      exact (measureReal_union_le _ _).trans
        (add_le_add hG ((I.typical_bound hg.toSchedule _).trans ht))
    refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hu hB))
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
    filter_upwards [hp,sampled I.countable,sampled (I.extra_countable a)] with y hp hy hu h
    by_contra h'
    exact h (I.no_residual hb hm hg hn he hgap hD hL ha hi hy hu hp
      (fun h => h' (.inl h)) (by_contra fun h => h' (.inr (.inl h)))
      (by_contra fun h => h' (.inr (.inr h))))
  rw [ite_eq_right hz,add_zero]
  refine le_trans ?_ hu
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
  filter_upwards [hp] with y hp h
  by_contra h'
  exact hz (visible hn he hgap hp hD hL h' (I.unpaid_pos h)).1

def initialCharge (e : Experiment) (n N : ℝ≥0) (L t : ℝ) (x : ℤ) (y : Input) (a : ℝ) :=
  if a ≤ t then ENNReal.ofReal (e.clipped n L x (split N a y)) else 0

def leftover (e : Experiment) (n : ℝ≥0) (L : ℝ) (x : ℤ) (y : Input) (a : ℝ) :=
  I.unpaid e n L x y a - initialCharge e n N L (r (3*m+1)+1) x y a

theorem initialCharge_measurable (e : Experiment) (n N : ℝ≥0) (L t : ℝ) (x : ℤ) :
    Measurable (Function.uncurry (initialCharge e n N L t x)) :=
  Measurable.ite (measurableSet_le measurable_snd measurable_const)
    ((e.clipped_measurable n L x).ennreal_ofReal.comp
      (show Measurable (fun p : Input × ℝ => split N p.2 p.1) by unfold split; fun_prop))
    measurable_const

theorem leftover_measurable (e : Experiment) (n : ℝ≥0) (L : ℝ) (x : ℤ) :
    Measurable (Function.uncurry (I.leftover e n L x)) :=
  (I.unpaid_measurable e n L x).sub (initialCharge_measurable e n N L _ x)

theorem leftover_mass (hb : 1 < b) (hm : 0 < m) (hg : Scales g r m A L)
    (hn : 8 ≤ (n:ℝ)) (he : e.Admissible ⌊(n:ℝ)^2⌋₊ gap) (hgap : 0 < gap)
    (hD : 0 ≤ D) (hL : 4+3*D ≤ L) (ha : a ∈ Set.Ioc (0:ℝ) N)
    {u v : ℝ} (hv : 0 ≤ v)
    (hx : (cutsLaw N a).real (exception n x D) ≤ u)
    (hG : Except law v (Global (I.enlarged a) N ⌊(n:ℝ)^2⌋₊ A))
    (ht : 2*exp (-η*m) ≤ v) :
    law.real {y | I.leftover e n L x y a ≠ 0} ≤
      u + if x ∈ sites n then 2*v else 0 := by
  by_cases ht' : a ≤ r (3*m+1)+1
  · have hl := split_law N ha
    have hu : law.real (split N a ⁻¹' exception n x D) ≤ u := by
      rw [hl.measureReal_preimage (exception_measurable _ _ _).nullMeasurableSet]
      exact hx
    refine le_trans ?_ (hu.trans (le_add_of_nonneg_right (by split <;> positivity)))
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
    filter_upwards [hl.quasiMeasurePreserving.ae (marked_at N a)] with y hp h
    by_contra h'
    have hh := Experiment.discarded_zero hn he.supported hp hD hL (z := x) h'
    have heq : e.combined x (split N a y) = e.clipped n L x (split N a y) := by
      unfold Experiment.combined Experiment.clipped
      unfold Experiment.discarded at hh
      linarith only [hh]
    apply h
    unfold leftover unpaid residual initialCharge
    rw [ite_eq_left ht',weight,heq]
    exact tsub_eq_zero_of_le tsub_le_self
  refine le_trans ?_ (I.unpaid_mass hb hm hg hn he hgap hD hL ha hx (lt_of_not_ge ht') hG ht)
  exact measureReal_mono (fun y hy h =>
    hy (by rw [leftover,h,zero_tsub])) (measure_ne_top _ _)

end Grid

end Annulus

end Coordinates

end Response

end
end KPZ
