module

public import KPZ.TimeDelay.Lattice
public import KPZ.Centered.Mean
public import KPZ.HeightMoments.Ledger

@[expose] public section

namespace KPZ.TimeDelay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Calibration Fields Comparison.Endpoint Intervals Profiles HeightMoments

variable {A E k K b c u R : ℝ} {n : ℕ} {s t : ℝ≥0} {ω : Slice}

theorem transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Slice}
    (h : MeasurePreserving f μ (clocks t))
    (hg : Except μ u (fun η => Between t R k K E (f η))) :
    Except (clocks t) u (Between t R k K E) := by
  change (clocks t).real {ω | Between t R k K E ω}ᶜ ≤ u
  rw [← h.measureReal_preimage (measurable_between _ _ _ _ _).compl.nullMeasurableSet]
  exact hg

theorem integers :
    ∃ b c C k K : ℝ, 0 < b ∧ 0 < c ∧ 1 ≤ C ∧ 0 < k ∧ 0 < K ∧
      ∀ A r : ℝ, 0 ≤ A → 1 ≤ r → ∀ᶠ n : ℕ in atTop,
        Except (clocks n) (2*C*exp (-r))
          (Between n (A*(b*(n:ℝ)^(2/3:ℝ))) k K (c*cubeScale n*(1+C*(r+log (2+A))^2))) := by
  obtain ⟨b,c,C,hb,hc,hC,h⟩ := deposition_window
  refine ⟨b,c,C,c/b^2/2,3*(c/b^2)/2,hb,hc,hC,by positivity,by positivity,?_⟩
  intro A r hA hr
  filter_upwards [h A r hA hr,eventually_gt_atTop 0] with n hn hn'
  rw [← NNReal.coe_natCast n]
  apply transfer (past_clock n)
  simp only [NNReal.coe_natCast]
  exact (hn.pull (Spatial.layer_law _ _ _)).imp fun η hv => hv.integer hn' hb hc

theorem wait (hst : s ≤ t) :
    ∀ᵐ η ∂process, ∀ i j : ℤ, score0 i j (η (0,s)) ≤ score0 i j (η (0,t)) := by
  filter_upwards [Intervals.concat s.coe_nonneg (NNReal.coe_le_coe.mpr hst),
    (initial_law t).quasiMeasurePreserving.ae (finite_depth t)] with η he hd i j
  rw [he] at hd ⊢
  exact Centered.score0_wait _ _ _ _ (hd _)

theorem Between.smaller {t : ℝ} (h : Between t R k K E ω) {R' : ℝ} (hR : R' ≤ R) :
    Between t R' k K E ω :=
  fun i hi j hj => h i (hi.trans hR) j (hj.trans hR)

theorem squeeze {a d : ℝ≥0} (ha : 1 ≤ a) (hat : a ≤ t) (htd : t ≤ d)
    (hat' : (t:ℝ) ≤ a+1) (htd' : (d:ℝ) ≤ t+1)
    (hk : 0 ≤ k) (hK : 0 ≤ K) (he : 0 ≤ E)
    (h₁ : Except (clocks a) u (Between a R k K (E*cubeScale a)))
    (h₂ : Except (clocks d) u (Between d R k K (E*cubeScale d))) :
    Except (clocks t) (u+u) (Between t R (k/2) (2*K) ((2*E+speed)*cubeScale t)) := by
  have ha₁ := NNReal.coe_le_coe.mpr ha
  rw [NNReal.coe_one] at ha₁
  have ha' := zero_lt_one.trans_le ha₁
  have ht := NNReal.coe_le_coe.mpr hat
  have hd := NNReal.coe_le_coe.mpr htd
  have ht' := ha'.trans_le ht
  have hd' := ht'.trans_le hd
  have ht₁ : 1 ≤ (t:ℝ) := by linarith
  have hu : 1 ≤ cubeScale t := one_le_rpow ht₁ (by norm_num)
  have hv : cubeScale d ≤ 2*cubeScale t := by
    apply (rpow_le_rpow hd'.le (show (d:ℝ) ≤ 2*t by linarith)
      (by norm_num : (0:ℝ) ≤ 1/3)).trans
    rw [mul_rpow (by norm_num) ht'.le]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  have hw : cubeScale a ≤ cubeScale d := rpow_le_rpow ha'.le (ht.trans hd) (by norm_num)
  apply transfer (initial_law t)
  apply ((h₁.pull (initial_law a)).and (h₂.pull (initial_law d))).eventually
  filter_upwards [wait hat,wait htd] with η h₁ h₂ h i hi j hj
  have hf := (h.1 i hi j hj).2
  have hg := (h.2 i hi j hj).1
  have hl : k/2*((j:ℝ)-i)^2/t ≤ k*((j:ℝ)-i)^2/d := by
    rw [div_le_div_iff₀ ht' hd']
    linarith only [mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ 2*t by linarith)
      (show 0 ≤ k*((j:ℝ)-i)^2 by positivity)]
  have hh : K*((j:ℝ)-i)^2/a ≤ 2*K*((j:ℝ)-i)^2/t := by
    rw [div_le_div_iff₀ ha' ht']
    linarith only [mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ 2*a by linarith)
      (show 0 ≤ K*((j:ℝ)-i)^2 by positivity)]
  have hb := le_mul_of_one_le_right speed_pos.le hu
  constructor
  · linarith only [hg,hl,h₂ i j,mul_le_mul_of_nonneg_left hv he,hb,
      mul_le_mul_of_nonneg_left htd' speed_pos.le]
  linarith only [hf,hh,h₁ i j,mul_le_mul_of_nonneg_left (hw.trans hv) he,hb,
    mul_le_mul_of_nonneg_left hat' speed_pos.le]

end
end KPZ.TimeDelay
