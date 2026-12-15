module

public import KPZ.Intrinsic.LimitMoment
public import KPZ.Intervals.Laws

@[expose] public section

namespace KPZ.Intrinsic

open MeasureTheory Filter Set Topology Interpolation Intervals Fields Calibration
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped ENNReal NNReal
noncomputable section

variable {W A : ℕ → ℝ} {p α C : ℝ} {K : Set R4up} {n : ℕ}

theorem vertex_mem (a : ℝ) (i : Vertex) (hp : 0 < p) :
    MemLp (value a i) (ENNReal.ofReal p) process := by
  apply MemLp.const_smul
  by_cases h : i.2.1 < i.2.2.2
  · let t := duration i.2.1 i.2.2.2
    have hm : Measurable (fun ω => (seed i.1 ω:ℝ)) := by fun_prop
    obtain ⟨m,hmp⟩ := exists_nat_gt p
    have hm' : 0 < m := by exact_mod_cast hp.trans hmp
    have hl : MemLp (fun ω => (seed i.1 ω:ℝ)) m (clocks t) := by
      rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable
        (by positivity) (by finiteness)]
      simpa only [ENNReal.toReal_natCast,Real.norm_eq_abs,Nat.abs_cast,
        Real.rpow_natCast] using seed_pow_integrable t i.1 m
    have hs : MemLp (score0 i.1 i.2.2.1) (ENNReal.ofReal p) (clocks t) := by
      have he : ENNReal.ofReal p ≤ m := by
        simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hmp.le
      apply (hl.mono_exponent he).mono' (measurable_score0 _ _).aestronglyMeasurable
      filter_upwards [finite_depth t] with ω hω
      rw [Real.norm_of_nonneg (score0_nonneg _ _ _)]
      exact score0_le_seed (hω _) _
    have hc := ((memLp_const (speed*t:ℝ)).sub hs).comp_measurePreserving
      (clock_law i.2.1 i.2.2.2)
    have he : raw i = fun ω => Q0 t i.1 i.2.2.1 (ω (i.2.1,i.2.2.2)) := by
      funext ω
      exact ite_eq_left h
    rw [he]
    exact hc
  rw [show raw i = fun _ => 0 from funext fun ω => ite_eq_right h]
  exact memLp_const _

theorem finitely_many (hk : IsCompact K) (n : ℕ) (w : ℝ) :
    {i | Near K n w i}.Finite := by
  have hc : Continuous (fun z : R4up => scale w n z.val) := by unfold scale; fun_prop
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨m,hm⟩ := exists_int_gt (L+1)
  have bound {x : ℝ} {i : ℤ} (hx : |x| ≤ L) (hi : Corner x i) : -m ≤ i ∧ i ≤ m := by
    have hh := abs_le.mp hi.close
    have he := abs_le.mp hx
    constructor <;> apply Int.cast_le (R := ℝ) |>.mp <;> push_cast <;> linarith
  apply (finite_Icc ((-m,-m,-m,-m) : Vertex) (m,m,m,m)).subset
  rintro i ⟨z,hz,hx,hs,hy,ht⟩
  have h := hL z hz
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at h
  obtain ⟨a,b⟩ := bound h.1 hx
  obtain ⟨c,d⟩ := bound h.2.1 hs
  obtain ⟨e,f⟩ := bound h.2.2.1 hy
  obtain ⟨g,k⟩ := bound h.2.2.2 ht
  exact ⟨⟨a,c,e,g⟩,b,d,f,k⟩

theorem line_bound {x : ℝ} {f : ℤ → ℝ} (h : ∀ i, Corner x i → |f i| ≤ C) :
    |line x f| ≤ C := by
  have hx := Int.fract_nonneg x
  have hy := sub_nonneg.mpr (Int.fract_lt_one x).le
  unfold line
  rw [smul_eq_mul,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hy,abs_of_nonneg hx]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h _ (.inl rfl)) hy)
    (mul_le_mul_of_nonneg_left (h _ (.inr rfl)) hx)).trans_eq (by ring)

theorem supPower_finite (n : ℕ) (w a : ℝ) (hk : IsCompact K) (hp : 0 < p) :
    (∫⁻ f, supPower K p f ∂(law n w a : Measure Passage)) ≠ ∞ := by
  let S := (finitely_many hk n w).toFinset
  let V (ω) := ∑ i ∈ S, ‖value a i ω‖
  have hm : Measurable V := by unfold V; fun_prop
  have hv : MemLp V (ENNReal.ofReal p) process :=
    memLp_finsetSum S (f := fun i ω => ‖value a i ω‖) (fun i _ => (vertex_mem _ i hp).norm)
  have he := hv.eLpNorm_ne_top
  let C := (eLpNorm V (ENNReal.ofReal p) process).toReal
  have hb := moment_of_norm hm hp (show 0 ≤ C from ENNReal.toReal_nonneg)
    (ENNReal.ofReal_toReal he).ge
  rw [law_eq,lintegral_map (supPower_measurable hk hp) (measurable_field _ _ _)]
  apply ne_of_lt
  apply lt_of_le_of_lt _ (hb.trans_lt ENNReal.ofReal_lt_top)
  apply lintegral_mono
  intro ω
  apply iSup_le
  intro z
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
  change |rectangle (scale w n z.val.val) (value a) ω| ≤ _
  rw [rectangle_apply]
  apply line_bound
  intro i hi
  apply line_bound
  intro j hj
  apply line_bound
  intro k hl
  apply line_bound
  intro l ht
  have hv : (i,j,k,l) ∈ S := Set.Finite.mem_toFinset _ |>.mpr
    ⟨_,z.property,hi,hj,hl,ht⟩
  rw [← Real.norm_eq_abs]
  exact (Finset.single_le_sum (f := fun i => ‖value a i ω‖) (fun _ _ => norm_nonneg _) hv).trans
    (le_abs_self _)

end
end KPZ.Intrinsic
