module

public import KPZ.Delay.Availability
public import KPZ.Response.Rightmost

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Response

variable {U M R T : ℕ} {d x z : ℤ} {ω : Slice}

def Long (x : ℤ) (U : ℕ) := {ω : Slice | ∃ B w, Path (ω B) x w ∧ U ≤ w.length}

theorem local_end (hd : FiniteDepth ω x) (hc : Consistent ω) (he : FreeEnd x z ω)
    (hh : ω ∉ Long x U) (hM : x.natAbs + U ≤ M) : Through x (ω (window 0 M)) [] z := by
  let W := window 0 M
  obtain ⟨B,w,hp,hz,hs⟩ := score_has_path he
  obtain ⟨v,hv,ev,sv,_⟩ := hp.insert (hc.sublist (Finset.subset_union_left (s₂ := W)))
  have hl : v.length < U := lt_of_not_ge (fun h => hh ⟨_,_,hv,h⟩)
  have hW : window x v.length ⊆ W := fun y hy => mem_window.mpr (by rw [mem_window] at hy; omega)
  have hw := hv.localize hW
  rw [hc _ _ Finset.subset_union_right] at hw
  refine ⟨seed x ω,⟨v,hw,ev.trans hz,hs.ge.trans sv⟩,?_⟩
  have h₁ : best (ω W) x = seed x ω :=
    le_antisymm (hd.le_seed _) (hs.ge.trans (sv.trans hw.le_best))
  rw [List.append_nil,h₁]
  have h₂ : best [] z = 0 := Nat.eq_zero_of_le_zero (best_le_depth _ _)
  simp [h₂]

theorem long_small (T : ℕ) (x : ℤ) :
    (clocks T).real (Long x (10*T)) ≤ exp (-(T:ℝ)) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((word_bound T x (10*T)).trans (min_le_right _ _))
  rw [ENNReal.toReal_ofReal (exp_pos _).le] at h
  refine h.trans (exp_monotone ?_)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right exp_one_lt_three.le (Nat.cast_nonneg (α := ℝ) T)]

theorem grade_of_short (hd : ω ∉ Long d U) (h₀ : ω ∉ Long 0 U) (B : Box) :
    Grade d U (ω B) := by
  refine ⟨?_,?_⟩
  · obtain ⟨w,hw,e⟩ := depth_attained (ω B) 0
    exact lt_of_not_ge fun h => h₀ ⟨B,w,hw,h.trans_eq e⟩
  obtain ⟨w,hw,e⟩ := depth_attained (ω B) d
  exact lt_of_not_ge fun h => hd ⟨B,w,hw,h.trans_eq e⟩

theorem terminal_lower (hd : d ∈ window 0 R) (hM : d.natAbs + 10*T ≤ M) :
    1 - (clocks T).real {ω | ¬CommonEnd R ω} - 2*exp (-(T:ℝ)) ≤
      (historyLaw (window 0 M) T).real (Terminal d (10*T)) := by
  let A := (fun ω : Slice => ω (window 0 M)) ⁻¹' Terminal d (10*T)
  let C := {ω | ¬ CommonEnd R ω}
  have h : Aᶜ ≤ᵐ[clocks T] C ∪ (Long 0 (10*T) ∪ Long d (10*T)) := by
    filter_upwards [finite_depth T,clocks_consistent T] with ω hw hc
    intro ha
    by_contra g
    have hg : ω ∉ C ∧ ω ∉ Long 0 (10*T) ∧ ω ∉ Long d (10*T) := by
      simpa only [Set.mem_union,not_or] using g
    obtain ⟨z,hz⟩ := not_not.mp hg.1
    exact ha ⟨⟨z,local_end (hw 0) hc (hz _ (by simp)).1 hg.2.1 (by omega),
      local_end (hw d) hc (hz _ hd).1 hg.2.2 hM⟩,grade_of_short hg.2.2 hg.2.1 _⟩
  have h₁ : (clocks T).real Aᶜ ≤ (clocks T).real C + (exp (-(T:ℝ)) + exp (-(T:ℝ))) :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)).trans
      ((measureReal_union_le _ _).trans (add_le_add_right ((measureReal_union_le _ _).trans
        (add_le_add (long_small T 0) (long_small T d))) _))
  rw [probReal_compl_eq_one_sub (MeasurableSet.of_discrete.preimage (measurable_pi_apply _))] at h₁
  rw [← (clocks_in T _).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  change 1 - (clocks T).real C - 2*exp (-(T:ℝ)) ≤ (clocks T).real A
  linarith

end
end KPZ.Delay
