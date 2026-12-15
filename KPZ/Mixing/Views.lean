module

public import KPZ.Mixing.Observe

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Calibration Comparison.Endpoint Response Equilibrium Real

variable {m : ℕ} {s : ℝ≥0} {ρ : ProbabilityMeasure Profile}
  {D R u : ℝ} {a b : ℤ} {ω : Slice}

def view (D : ℝ) (a : ℤ) := boxes (Equiv.addRight a) (band 0 (D/4))

theorem in_view {x : ℤ} : x ∈ view D a ↔ |(x:ℝ) - a| ≤ D/4 := by
  simp [view,boxes,Finset.mem_map_equiv,mem_band,sub_eq_add_neg]

theorem views_disjoint (hD : 0 < D) (h : D ≤ |(a:ℝ)-b|) :
    Disjoint (view D a) (view D b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rw [in_view,abs_sub_comm] at hx
  rw [in_view] at hy
  linarith only [hx,hy,h,hD,abs_sub_le (a:ℝ) x b]

def Test.restricted (F : Test m) (ρ : ProbabilityMeasure Profile) (a : ℤ)
    (w : History) :=
  F.run (nodes m 0 (Profiles.c ρ m)
    (evolve 1 (initial 0) (w.map (Equiv.addRight a).symm)))

def Test.finite (F : Test m) (ρ : ProbabilityMeasure Profile) (D : ℝ) (a : ℤ) (ω : Slice) :=
  F.restricted ρ a (ω (view D a))

theorem Test.boxed (F : Test m) (ρ : ProbabilityMeasure Profile) (D : ℝ) (a : ℤ) :
    UnitBound (F.finite ρ D a) :=
  ⟨(show Measurable (F.restricted ρ a) from .of_discrete).comp (measurable_pi_apply _),
    fun _ => F.bounded _⟩

theorem Test.agree (F : Test m) (ρ : ProbabilityMeasure Profile)
    (hm : (m:ℝ) ≤ spatialWidth s) (hD : R*spatialWidth s ≤ D/4)
    (hω : Regular (relabel (Equiv.addRight a) ω)) (h : Flat s R (relabel (Equiv.addRight a) ω)) :
    F.flat ρ a ω = F.finite ρ D a ω := by
  have he (i : ℕ) (hi : i ≤ m) :
      evolved 0 ω (a+i) = evolve 1 (initial 0)
        ((ω (view D a)).map (Equiv.addRight a).symm) i := by
    have hx : |((i:ℤ):ℝ)| ≤ spatialWidth s := by
      simpa using (Nat.cast_le.mpr hi : (i:ℝ) ≤ m).trans hm
    have hB : ∀ x : ℤ, |(x:ℝ)| ≤ R*spatialWidth s → x ∈ band 0 (D/4) :=
      fun x hx => mem_band.mpr (by simpa using hx.trans hD)
    have hh := (h _ hx).2 _ hB
    have ht := evolved_translate a 0 hω i
    rw [show translate a 0 = 0 from rfl,show walk a 0 = 0 by simp [walk],sub_zero,add_comm] at ht
    exact ht.symm.trans hh
  apply congrArg F.run
  funext i
  have hz := he 0 (Nat.zero_le _)
  rw [Nat.cast_zero,add_zero] at hz
  simp only [nodes,he _ (Nat.le_of_lt_succ i.isLt),hz,zero_add]

theorem Test.local_error (F : Test m) (ρ : ProbabilityMeasure Profile) (a : ℤ)
    (hm : (m:ℝ) ≤ spatialWidth s) (hD : R*spatialWidth s ≤ D/4)
    (h : Except (clocks s) u (Flat s R)) :
    error (coupling ρ s) (F.flat ρ a ∘ Prod.snd) (F.finite ρ D a ∘ Prod.snd) ≤ 2*u := by
  rw [coupling,error_comp (F.fresh ρ a) (F.boxed ρ D a) (measurePreserving_snd
    (μ := (ρ : Measure Profile)) (ν := clocks s))]
  apply error_except (F.fresh ρ a) (F.boxed ρ D a)
  have hl := relabel_clocks (Equiv.addRight a) s
  apply (h.pull hl).eventually
  filter_upwards [hl.quasiMeasurePreserving.ae (regular_ae s)] with ω hω
  exact F.agree ρ hm hD hω


variable {ι : Type*} [Fintype ι]

theorem independent_views {a : ι → ℤ} (hD : 0 < D)
    (ha : Pairwise (fun i j => D ≤ |(a i:ℝ)-a j|))
    {m : ι → ℕ} (F : ∀ i, Test (m i)) (ρ : ProbabilityMeasure Profile) (s : ℝ≥0) :
    iIndepFun (fun i => (F i).finite ρ D (a i) ∘ Prod.snd) (coupling ρ s) := by
  let f (i : ι) := (F i).finite ρ D (a i)
  have hm (i) : Measurable (f i) := ((F i).boxed ρ D (a i)).measurable
  have hi : iIndepFun f (clocks s) :=
    (clocks_iIndep (fun i => view D (a i)) (fun _ _ h => views_disjoint hD (ha h)) s).comp
      (fun i => (F i).restricted ρ (a i)) (fun _ => .of_discrete)
  have he : MeasurePreserving Prod.snd (coupling ρ s) (clocks s) := measurePreserving_snd
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((hm i).comp he.measurable).aemeasurable)).mpr
  change (coupling ρ s).map ((fun x i => f i x) ∘ Prod.snd) =
    Measure.pi (fun i => (coupling ρ s).map (f i ∘ Prod.snd))
  rw [← Measure.map_map (Measurable.of_eval hm) he.measurable,he.map_eq,
    hi.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)]
  simp only [← Measure.map_map (hm _) he.measurable,he.map_eq]


theorem compare_views (hρ : StationarySlopes ρ) {a : ι → ℤ} (hD : 0 < D)
    (ha : Pairwise (fun i j => D ≤ |(a i:ℝ)-a j|))
    {m : ι → ℕ} (hm : ∀ i, (m i:ℝ) ≤ spatialWidth s)
    (F : ∀ i, Test (m i)) {ε : ℝ}
    (hg : ∀ i, error (coupling ρ s)
      ((F i).equilibrium ρ (a i) ∘ current) ((F i).flat ρ (a i) ∘ Prod.snd) ≤ ε)
    (hf : Except (clocks s) u (Flat s R)) (hR : R*spatialWidth s ≤ D/4) :
    bias (ρ : Measure Profile) (fun i => (F i).equilibrium ρ (a i)) ≤
      2 * Fintype.card ι * (ε + 2*u) := by
  have hc : MeasurePreserving current (coupling ρ s) (ρ : Measure Profile) := hρ.stationary s
  have hh (i) := ((F i).stationary ρ (a i)).comp hc.measurable
  have hl (i) := ((F i).boxed ρ D (a i)).comp (measurable_snd (α := Profile))
  rw [← bias_comp (fun i => (F i).stationary ρ (a i)) hc]
  apply bias_le hh hl (independent_views hD ha F ρ s)
  intro i
  exact (error_triangle (hh i) (((F i).fresh ρ (a i)).comp measurable_snd) (hl i)).trans
    (add_le_add (hg i) ((F i).local_error ρ _ (hm i) hR hf))

end
end KPZ.Mixing
