module

public import KPZ.Response.FixedMark

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Fields Calibration Marks

namespace Motion

open Truncation

variable {n t : ℝ≥0} {a b ε c q η : ℝ}

theorem log_absorb (b : ℝ) (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ n : ℝ≥0 in atTop, (log (n:ℝ))^b ≤ c*(n:ℝ)^a := by
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [ht.eventually ((isLittleO_log_rpow_rpow_atTop b ha).def hc),
    eventually_gt_atTop 0] with n hn hn'
  have hp := NNReal.coe_pos.mpr hn'
  simp only [id_eq,norm_eq_abs,abs_of_pos (rpow_pos_of_pos hp a)] at hn
  exact (le_abs_self _).trans hn

theorem log_scale_absorb (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ n : ℝ≥0 in atTop, scale n ≤ c*(n:ℝ)^a := by
  simpa [scale,rpow_two] using log_absorb 2 hc ha

def Growth (c η : ℝ) : Prop :=
  ∀ s t : ℝ≥0, 1 ≤ s → s ≤ t → c*((t:ℝ)/s)^η ≤ beta t / beta s

theorem Growth.lower (hg : Growth c η) (ht : 1 ≤ t) : c*(t:ℝ)^η ≤ beta t := by
  have he := hg 1 t le_rfl ht
  rw [NNReal.coe_one,div_one] at he
  exact he.trans (div_le_self (beta_pos _).le (beta_one_le 1))

theorem Growth.early (hg : Growth c η) (hc : 0 < c) (hη : 0 < η)
    (hε : 0 < ε) (hn : 1 ≤ n) (ht : 1 ≤ t) (ht' : (t:ℝ) ≤ (n:ℝ)^(1-ε)) :
    c*(n:ℝ)^(ε*η/2)*spatialWidth t ≤ (n:ℝ)^(-(ε*η/2))*spatialWidth n := by
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have ht₀ := zero_lt_one.trans_le ht
  have htn : t ≤ n := NNReal.coe_le_coe.mp (ht'.trans
    (by simpa using rpow_le_rpow_of_exponent_le hn₁ (show 1-ε ≤ 1 by linarith)))
  have h₁ : (n:ℝ)^ε ≤ (n:ℝ)/t := by
    rwa [le_div_iff₀ (NNReal.coe_pos.mpr ht₀),← le_div_iff₀' (by positivity : 0 < (n:ℝ)^ε),
      ← show (n:ℝ)^(1-ε) = (n:ℝ)/(n:ℝ)^ε by
        rw [rpow_sub hn₀,rpow_one]]
  have h₂ := (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) h₁ hη.le) hc.le).trans (hg t n ht htn)
  have h₃ := (div_le_div_iff₀ (spatialWidth_pos (ht₀.trans_le htn)) (beta_pos _)).mp
    (spatialWidth_ratio ht₀ htn).2
  have h₄ : beta n / beta t ≤ spatialWidth n / spatialWidth t :=
    (div_le_div_iff₀ (beta_pos _) (spatialWidth_pos ht₀)).mpr (by linarith only [h₃])
  rw [← rpow_mul hn₀.le] at h₂
  have hh := (le_div_iff₀ (spatialWidth_pos ht₀)).mp (h₂.trans h₄)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^(ε*η/2))
  rw [← mul_assoc _ _ (spatialWidth n),← rpow_add hn₀,add_neg_cancel,rpow_zero,one_mul,
    ← mul_assoc,mul_left_comm _ c,← rpow_add hn₀,show ε*η/2+ε*η/2 = ε*η by ring]
  exact hh

theorem Growth.gaps {H : ℝ} (hg : Growth c η) (hc : 0 < c) (hη : 0 < η)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hH : 0 < H) (p : ℝ) :
    let a := ε*η/2
    ∀ᶠ n : ℝ≥0 in atTop,
      2*(10*(n:ℝ)^(a/2))+1 < (n:ℝ)^(-a)*spatialWidth n ∧
      ∀ t : ℝ≥0, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)^(1-ε) →
        2*(H*(scale n)^p*(maxSpeed*spatialWidth t))+1 < (n:ℝ)^(-a)*spatialWidth n := by
  let a := ε*η/2
  have ha : 0 < a := by unfold a; positivity
  have hw := spatialWidth_pos (show (0:ℝ≥0) < 1 from one_pos)
  have hV := maxSpeed_pos
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hn := ((tendsto_rpow_atTop (half_pos ha)).comp ht).eventually
    (eventually_gt_atTop (21/(c*spatialWidth 1)))
  filter_upwards [hn,eventually_ge_atTop 1,
    log_absorb ((↑(2:ℕ):ℝ)*p) (by positivity : 0 < c/(4*H*maxSpeed)) ha] with n hn hn' hl
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hn₀ := zero_lt_one.trans_le hn₁
  have h₁ : 2*(10*(n:ℝ)^(a/2))+1 < c*(n:ℝ)^a*spatialWidth 1 := by
    change 21/(c*spatialWidth 1) < (n:ℝ)^(a/2) at hn
    have h₂ := (div_lt_iff₀ (by positivity : 0 < c*spatialWidth 1)).mp hn
    have h₃ := mul_lt_mul_of_pos_right h₂ (by positivity : 0 < (n:ℝ)^(a/2))
    rw [mul_right_comm _ (c*spatialWidth 1),← rpow_add hn₀,add_halves] at h₃
    linarith only [h₃,one_le_rpow hn₁ (half_pos ha).le]
  refine ⟨h₁.trans_le (hg.early hc hη hε hn' le_rfl
    (by simpa using one_le_rpow hn₁ (sub_nonneg.mpr hε'))),?_⟩
  intro t ht ht'
  have ht₀ := zero_lt_one.trans_le ht
  have h₂ := mul_le_mul_of_nonneg_left (spatialWidth_mono zero_lt_one ht)
    (by positivity : 0 ≤ c*(n:ℝ)^a)
  rw [rpow_natCast_mul (log_nonneg hn₁),div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hl
  refine lt_of_lt_of_le ?_ (hg.early hc hη hε hn' ht ht')
  change 2*(H*((log (n:ℝ))^2)^p*(maxSpeed*spatialWidth t))+1 <
    c*(n:ℝ)^a*spatialWidth t
  linarith only [mul_le_mul_of_nonneg_right hl (spatialWidth_pos ht₀).le,h₁,h₂,
    one_le_rpow hn₁ (half_pos ha).le]

theorem early_displacement (ha : AngularContraction) (hc : Fields.CenteredTail) (hg : BetaGrowth)
    (hs : SuperlinearLoss) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ a C : ℝ, 0 < a ∧ 1 ≤ C ∧ ∀ b : ℝ, ∀ᶠ n : ℝ≥0 in atTop,
      ∀ N : ℝ≥0, n ≤ N → ∀ t : ℝ≥0, 0 < t → (t:ℝ) ≤ (n:ℝ)^(1-ε) →
      ∃ D : ℝ, 0 ≤ D ∧ 2*D+1 < (n:ℝ)^(-a)*spatialWidth n ∧
        ∀ x : ℤ, (cutsLaw N t).real {p | ¬Displacement x ((log (n:ℝ))^b) D p} ≤
          C*N*exp (-scale n) := by
  obtain ⟨H,C,p,δ,hH,hC,hp,hδ,h⟩ := near_free_motion ha hc hg hs
  obtain ⟨c,η,hc,hη,hg⟩ := hg
  have hg : Growth c η := hg
  let a := ε*η/2
  let q := a/2
  have hq : 0 < q := by unfold q a; positivity
  have hH₀ := zero_lt_one.trans_le hH
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine ⟨a,max 1 C,by unfold a; positivity,le_max_left _ _,fun b => ?_⟩
  filter_upwards [eventually_gt_atTop 1,hg.gaps hc hη hε hε' hH₀ p,
    ((tendsto_rpow_atTop hq).comp ht).eventually_ge_atTop (T:ℝ),
    scale_tendsto.eventually_ge_atTop 1,log_scale_absorb zero_lt_one hq,
    log_scale_absorb zero_lt_one (mul_pos hq hδ),log_absorb b hc (mul_pos hq hη)]
    with n hn hw hT' hu hu₁ hu₂ hl N hN t ht ht'
  have hn₁ : 1 < (n:ℝ) := by exact_mod_cast hn
  have hnt : (n:ℝ)^(1-ε) < n := by
    simpa using rpow_lt_rpow_of_exponent_lt hn₁ (show 1-ε < 1 by linarith)
  have htN : t < N := (NNReal.coe_lt_coe.mp (ht'.trans_lt hnt)).trans_le hN
  rw [one_mul] at hu₁ hu₂
  by_cases hsmall : (t:ℝ) ≤ (n:ℝ)^q
  · refine ⟨10*(n:ℝ)^q,by positivity,hw.1,fun x => ?_⟩
    have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hn.le.trans hN
    apply (short_displacement (by linarith only [hsmall,hu₁] :
      9*(t:ℝ)+scale n ≤ 10*(n:ℝ)^q) x).trans
    exact le_mul_of_one_le_left (exp_pos _).le
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hN₁)
  have htq := (not_le.mp hsmall).le
  have ht₁ : 1 ≤ t := NNReal.coe_le_coe.mp (by
    simpa using (one_le_rpow hn₁.le hq.le).trans htq)
  have htT : T ≤ t := NNReal.coe_le_coe.mp (hT'.trans htq)
  have h₁ := hw.2 t ht₁ ht'
  have hv := maxSpeed_pos
  have hw := spatialWidth_pos ht
  have h₂ : scale n ≤ (t:ℝ)^δ := by
    rw [rpow_mul n.coe_nonneg] at hu₂
    exact hu₂.trans (rpow_le_rpow (by positivity) htq hδ.le)
  have h₃ : (log (n:ℝ))^b ≤ beta t := by
    rw [rpow_mul n.coe_nonneg] at hl
    exact hl.trans ((mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) htq hη.le) hc.le).trans (hg.lower ht₁))
  refine ⟨_,by positivity,h₁,fun x =>
    (weaken h₃ x).trans ((displacement_bound ht htN le_rfl x).trans
      ((hT t htT _ hu h₂ N htN.le).trans ?_))⟩
  gcongr
  exact le_max_right _ _

end Motion

end Response

end
end KPZ
