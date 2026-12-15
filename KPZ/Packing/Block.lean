module

public import KPZ.Packing.Join

@[expose] public section

namespace KPZ.Packing

open MeasureTheory Filter Topology Records
open scoped NNReal ENNReal Witness
noncomputable section

def coefficient (K : ℝ) (D : ℕ) := 40 + 32*D + K
def errorFactor : ℝ := 2*101^2 + 17

variable {b c K p R : ℝ} {k₀ k j w n d m D L : ℕ}

theorem failure_three {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P Q R S : Ω → Prop} {u v w : ℝ}
    (h₁ : μ.real {ω | ¬P ω} ≤ u) (h₂ : μ.real {ω | ¬Q ω} ≤ v)
    (h₃ : μ.real {ω | ¬R ω} ≤ w) (h : ∀ ω, P ω → Q ω → R ω → S ω) :
    μ.real {ω | ¬S ω} ≤ u + v + w := by
  apply le_trans _ ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add h₁ h₂)) h₃))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  by_cases hp : P ω
  · by_cases hq : Q ω
    · exact .inr (fun hr => hω (h ω hp hq hr))
    · exact .inl (.inr hq)
  · exact .inl (.inl hp)

theorem long_estimate (hb : |b| < 1) (hK : 0 ≤ K)
    (hw : 1 ≤ w) (hj : 1 ≤ j) (hs : 2^j*w = 2^k) (hL : 2^k ≤ L) (ha : j^2*w ≤ L)
    (ht : 41*(↑(j^2*w:ℕ):ℝ) ≤ (directSpeed b - |b|)*d)
    (hR : 40*(↑(j^2*w:ℕ):ℝ) + 32*d + K*w ≤ R)
    (hp : p < crossingChance b K w m) (hp' : p < 1) (hj' : (1-p)^j ≤ 1/64)
    (hd : ∀ c : ℝ, ∀ᶠ B : Box in atTop,
      (grid 1 d).real {ω | ¬Direct c b L d (slices ω B)} ≤ 101^2/(32:ℝ)^j)
    (c : ℝ) :
    ∀ᶠ B : Box in atTop, (grid 1 (d+m+d)).real
      {ω | ¬Connector c b (2^k) R (d+m+d) (slices ω B)} ≤ errorFactor/32^j := by
  have h₁ := part_estimate (show 0+d ≤ d+m+d by omega) (hd c)
  have h₂ := part_estimate (show d+m ≤ d+m+d by omega)
    (tried_estimate (c+b*d) hw hp hp' hj')
  have h₃ := part_estimate (show d+m+d ≤ d+m+d from le_rfl) (hd (c+b*((d+m:ℕ):ℝ)))
  filter_upwards [h₁,h₂,h₃] with B h₁ h₂ h₃
  rw [show errorFactor/32^j = 101^2/(32:ℝ)^j + 17/32^j + 101^2/32^j by
    unfold errorFactor; ring]
  apply failure_three _ h₁ h₂ h₃
  intro ω hl hm hr
  have hu : (((slices ω B).drop 0).take d).length = d := by simp
  have hv : (((slices ω B).drop d).take m).length = m := by
    rw [List.length_take,List.length_drop,slices_length]
    omega
  have h := long_connector hb hK hw hj hs hL ha ht hR hu hv hl hm hr
  rw [List.drop_zero,← List.take_add,← List.take_add,List.take_of_length_le
    (by rw [slices_length])] at h
  exact h

theorem radius (hK : 0 ≤ K) (hj : 1 ≤ j) (w D : ℕ) :
    40*(↑(j^2*w:ℕ):ℝ) + 32*(↑(D*(j^2*w):ℕ):ℝ) + K*w ≤
      coefficient K D * (j:ℝ)^2 * w := by
  have h : (w:ℝ) ≤ (j:ℝ)^2 * w := by
    exact_mod_cast Nat.le_mul_of_pos_left w (Nat.one_le_pow 2 j hj)
  unfold coefficient
  push_cast
  linarith [mul_le_mul_of_nonneg_left h hK]

theorem connector_estimate (hb : |b| < 1) (hK : 0 ≤ K) (hp : p < 1)
    (hD : 1 ≤ D) (hD' : 41 ≤ (directSpeed b - |b|)*D)
    (hk : 8 ≤ k) (hd : DirectScale b k) (h : Ready b K p k₀ k L)
    (hj : 1 ≤ j) (hj' : (1-p)^j ≤ 1/64) (hl : j ≤ last k L) (c : ℝ) :
    ∀ᶠ B : Box in atTop, (grid 1 (mesh L j)).real
      {ω | ¬Connector c b (2^k) (coefficient K D * (j:ℝ)^2 * width k j)
        (mesh L j) (slices ω B)} ≤ errorFactor/32^j := by
  let w := width k j
  let d := D*(j^2*w)
  let l := mesh L j
  have hw : 1 ≤ w := width_pos _ _
  have ha : w ≤ j^2*w := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hj)
  have had : j^2*w ≤ d := Nat.le_mul_of_pos_left _ hD
  have hjk : j ≤ k := by have := h.level_bound hl; omega
  have hR := radius hK hj w D
  by_cases hm : l ≤ 2*d
  · have h₁ : 1+16*l ≤ coefficient K D * (j:ℝ)^2 * w := by
      have hs : (1:ℝ) ≤ (↑(j^2*w:ℕ):ℝ) := by exact_mod_cast hw.trans ha
      have hu : (l:ℝ) ≤ 2*(↑(D*(j^2*w):ℕ):ℝ) := by unfold d at hm; exact_mod_cast hm
      linarith [mul_nonneg hK (Nat.cast_nonneg w)]
    filter_upwards [hd.estimate l (h.mesh_cutoff hl) L j h.positive h.cubic hjk c] with B hB
    apply le_trans _ (hB.trans (div_le_div_of_nonneg_right
      (show (101:ℝ)^2 ≤ errorFactor by norm_num [errorFactor]) (by positivity)))
    apply measureReal_mono _ (measure_ne_top _ _)
    exact fun _ hf hp => hf (short_connector hb (one_le_pow₀ (by norm_num))
      (by exact_mod_cast h.linear) h₁ (hd.slack l (h.mesh_cutoff hl)) hp)
  · let m := l-2*d
    have he : mesh L j = d+m+d := by change l = _; unfold m; omega
    have h₁ : 2^cutoff k ≤ d := by
      apply le_trans _ (ha.trans had)
      apply le_trans _ (h.width_lower hl)
      apply Nat.pow_le_pow_right (by decide)
      unfold cutoff
      omega
    have h₂ : l ≤ L := (Nat.le_mul_of_pos_left _ (show 0 < 16^j by positivity)).trans
      (h.mesh_upper hl).le
    have h₃ : 41*(↑(j^2*w:ℕ):ℝ) ≤ (directSpeed b - |b|)*d := by
      rw [show (d:ℝ) = D*(↑(j^2*w:ℕ):ℝ) by rw [← Nat.cast_mul],← mul_assoc]
      exact mul_le_mul_of_nonneg_right hD' (Nat.cast_nonneg _)
    have h₄ := h.crossing hl (n := m) (by unfold m; omega)
      (by change m ≤ l; unfold m; omega)
    rw [he]
    exact long_estimate hb hK hw hj (h.width_scale hl) h.linear (had.trans (by omega))
      h₃ hR h₄ hp hj' (hd.estimate d h₁ L j h.positive h.cubic hjk) c

end
end KPZ.Packing
