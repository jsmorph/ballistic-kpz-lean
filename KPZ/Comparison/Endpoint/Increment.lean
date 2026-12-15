module

public import KPZ.Comparison.Endpoint.Neighborhood

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}
  {h v S T' : ℝ≥0} {a' R L : ℝ} {x' : ℤ} {ρ : Timeline}

def Increment (b : Bool) (a : ℝ) (T : ℝ≥0) (x : ℤ) (a' : ℝ) (T' : ℝ≥0) (x' z : ℤ)
    (E : ℝ) (ρ : Timeline) :=
  |cost b T (piece b a T ρ) x z - cost b T' (piece b a' T' ρ) x' z| ≤ E

theorem Hypotheses.perturb (hh : Hypotheses) (hD : 1 ≤ D) :
    ∃ H P : ℝ, 0 < H ∧ 0 < P ∧ ∀ r : ℝ, 1 ≤ r → ∀ h : ℝ≥0, 1 ≤ h →
      ∀ (b : Bool) (a a' : ℝ) (T T' : ℝ≥0), 0 < T → 0 < T' →
        a+T = a'+T' → |(T:ℝ)-T'| ≤ h → ∀ x x' z : ℤ,
          |(z:ℝ)-x| ≤ D*spatialWidth T → |(z:ℝ)-x'| ≤ D*spatialWidth T' →
          |(x:ℝ)-x'| ≤ spatialWidth h →
          Except process (H*exp (-r)) (Perturb b a T x a' T' x' z (H*r^P*beta h)) := by
  obtain ⟨C,p,H,P,δ,hC,hp,hH,hP,hδ,hb,hm,hn⟩ := hh.nearby hD
  obtain ⟨S,hn⟩ := eventually_atTop.mp hn
  obtain ⟨L,q,hL,hq,hl⟩ := choose_gap S hδ
  have hH₀ := zero_lt_one.trans_le (hC.trans hH)
  have hP₀ := hp.trans_le hP
  refine ⟨4*H*L,P+q,by positivity,by positivity,?_⟩
  intro r hr h hh b a a' T T' hT hT' he hd x x' z hz hz' hx
  obtain ⟨t,ht,hl,hv⟩ := hl _ hr h hh
  have hh₀ := zero_lt_one.trans_le hh
  have ht₁ := le_trans (by simp [two_mul] : h ≤ 2*h) ht
  have ht₀ := hh₀.trans_le ht₁
  have h₀ := zero_lt_one.trans_le hr
  have h₁ : 3*H ≤ 4*H*L := by nlinarith
  have hf (w : ℝ≥0) (hw : 0 < w) (hw' : w ≤ 2*t) :
      H*r^P*beta w ≤ 2*H*L*r^(P+q)*beta h := by
    have hh := shorter_beta hh₀ ht₀ hw ht hl hw'
    rw [rpow_add h₀]
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ H*r^P)]
  by_cases hlt : t ≤ T
  · obtain ⟨v,hhv,htv,hvt,he',hd'⟩ := end_gap he hd ht hlt
    have hv₀ := hh₀.trans_le hhv
    have hv' (w : ℝ≥0) (hw : t ≤ 2*w) := hn w (hv w hw).1 _ hr (hv w hw).2 b
    have h₃ := (hv' v htv x').imp
      (fun _ g => g.mono hv₀ (le_max_right _ _) le_rfl)
    have h₄ := (hv' T (hlt.trans (by simp [two_mul])) x).imp
      (fun _ g => g.mono hT (le_max_left _ _) le_rfl)
    have hi := perturb_long (hm T t (hh.trans ht₁) hlt r hr x z hz b a) h₃ h₄
      (one_le_mul_of_one_le_of_one_le hC (one_le_rpow hr hp.le)) he' hd' hh₀ hhv htv hlt hx hz
    apply (hi.mono (show H*exp (-r)+H*exp (-r)+H*exp (-r) ≤ 4*H*L*exp (-r) by
      linarith only [mul_le_mul_of_nonneg_right h₁ (exp_pos (-r)).le])).imp
    intro ρ hw
    unfold Perturb at *
    have ht' := hf t ht₀ (by simp [two_mul])
    linarith only [hw,hf v hv₀ hvt,ht',
      mul_le_mul_of_nonneg_right (power_mono hr (zero_le_one.trans hC) hH hP) (beta_pos t).le]
  · have ht' : T ≤ 2*t := (le_of_not_ge hlt).trans (by simp [two_mul])
    have ht'' : T' ≤ 2*t := by
      rw [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_ofNat]
      linarith only [(abs_le.mp hd).1,NNReal.coe_le_coe.mpr ht₁,NNReal.coe_le_coe.mpr (le_of_not_ge hlt)]
    have hi := ((hb T r hr b x).pull (piece_law b a T)).and
      ((hb T' r hr b x').pull (piece_law b a' T'))
    apply (hi.mono (show H*exp (-r)+H*exp (-r) ≤ 4*H*L*exp (-r) by
      linarith only [mul_le_mul_of_nonneg_right h₁ (exp_pos (-r)).le,
        show 0 < H*exp (-r) by positivity])).imp
    rintro ρ ⟨hg,hg'⟩
    unfold Perturb
    linarith only [abs_le.mp (hg z hz),abs_le.mp (hg' z hz'),hf T hT ht',hf T' hT' ht'']

theorem Hypotheses.increment (hh : Hypotheses) (hD : 1 ≤ D) :
    ∃ H P : ℝ, 0 < H ∧ 0 < P ∧ ∀ r : ℝ, 1 ≤ r → ∀ h : ℝ≥0, 1 ≤ h →
      ∀ (b : Bool) (a a' : ℝ) (T T' : ℝ≥0), 0 < T → 0 < T' →
        a+T = a'+T' → |(T:ℝ)-T'| ≤ h → ∀ x x' z : ℤ,
          |(z:ℝ)-x| ≤ D*spatialWidth T → |(z:ℝ)-x'| ≤ D*spatialWidth T' →
          |(x:ℝ)-x'| ≤ spatialWidth h →
          Except process (H*exp (-r)) (Increment b a T x a' T' x' z (H*r^P*beta h)) := by
  obtain ⟨H,P,hH,hP,h⟩ := hh.perturb hD
  refine ⟨2*H,P,by positivity,hP,?_⟩
  intro r hr s hs b a a' T T' ht ht' he hd x x' z hz hz' hx
  have h₁ := h r hr s hs b a a' T T' ht ht' he hd x x' z hz hz' hx
  have h₂ := h r hr s hs b a' a T' T ht' ht he.symm (by rwa [abs_sub_comm]) x' x z hz' hz
    (by rwa [abs_sub_comm])
  apply ((h₁.and h₂).mono
    (by ring_nf; exact le_rfl : H*exp (-r)+H*exp (-r) ≤ 2*H*exp (-r))).imp
  rintro ρ ⟨hg,hg'⟩
  unfold Perturb at hg hg'
  rw [Increment,abs_le]
  constructor <;> linarith only [hg,hg']

end
end KPZ.Comparison.Endpoint
