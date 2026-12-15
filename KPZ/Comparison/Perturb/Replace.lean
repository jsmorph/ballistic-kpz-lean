module

public import KPZ.Comparison.Perturb.Split

@[expose] public section

namespace KPZ.Comparison.Perturb

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape Motion

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}
  {V : Set ℝ} {s₀ t₀ Δ : ℝ} {X Y : ℤ}
  {κ : ℝ≥0} {m : ℕ}
  {a' d' : ℝ} {i' o' : ℤ}
  {J : ℝ}

theorem Nearby.shift (ht : Nearby h t R m) (hl : Length h R m) (hx : |x-y| ≤ spatialWidth h)
    (hy : |z-y| ≤ U*spatialWidth m) : |z-x| ≤ (2*U+1)*spatialWidth t := by
  have hh := zero_lt_one.trans_le hl.scale
  have hw := spatialWidth_pos (hh.trans_le hl.self.scale)
  have hu := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hy) hw
  have h₀ := abs_sub_le z y x
  rw [abs_sub_comm y x] at h₀
  linarith only [h₀,hx,hy,spatialWidth_mono hh ht.scale,mul_le_mul_of_nonneg_left ht.width hu]

theorem Ready.replace (h₀ : Ready A R U J S n h ρ) (hl : Length h R m)
    (hp : Pair S n h A a d a' d' i o i' o')
    (hs : Problem S n A a d i o ρ) (hw : Split S a d e f i o j k ρ)
    (he : e-a = m) (hf : d-f = m) (h₁ : e < f) :
    passage a' d' i' o' ρ - passage a d i o ρ ≤ 20*R^2*beta h := by
  have h₂ : a' < e := by linarith only [he,hl.away,(abs_le.mp hp.start).2]
  have h₃ : f < d' := by linarith only [hf,hl.away,(abs_le.mp hp.finish).1]
  have h₄ : duration a e = m := NNReal.eq (by rw [span hw.left.time.le,he,NNReal.coe_natCast])
  have h₅ : duration f d = m := NNReal.eq (by rw [span hw.right.time.le,hf,NNReal.coe_natCast])
  have h₆ : Nearby h (duration a' e) R m := by
    apply hl.near
    rw [span h₂.le,← he,show e-a'-(e-a) = -(a'-a) by ring,abs_neg]
    exact hp.start
  have h₇ : Nearby h (duration f d') R m := by
    apply hl.near
    rw [span h₃.le,← hf,show d'-f-(d-f) = d'-d by ring]
    exact hp.finish
  have h₈ := h₀.move hs hw.left (by rw [h₄]; exact hl.self.scale)
  have h₉ := h₀.move hs hw.right (by rw [h₅]; exact hl.self.scale)
  rw [h₄] at h₈
  rw [h₅] at h₉
  have hi := h₀.initial hp.changed
  have hx := hp.changed.first hw.left.right h₂ (h₁.trans h₃).le
  have hy := hp.changed.last hw.right.left (h₂.trans h₁).le h₃
  obtain ⟨hx',hl'⟩ := h₀.change hx (Or.inl hi.1) h₆.scale h₆.long (h₆.shift hl hp.left h₈.1)
  have hz := h₇.shift hl hp.right (z := k) (by rw [abs_sub_comm]; exact h₉.1)
  rw [abs_sub_comm] at hz
  obtain ⟨hy',hr'⟩ := h₀.change hy (Or.inr hi.2) h₇.scale h₇.long hz
  have ht := hw.replace h₀.coherent hp.changed.start hp.changed.finish h₂ h₃ h₁ hx' hy'
  have hR := zero_le_one.trans h₀.cost
  have hb := mul_le_mul_of_nonneg_left hl.self.cost hR
  have hc := mul_le_mul_of_nonneg_left h₆.cost hR
  have hd := mul_le_mul_of_nonneg_left h₇.cost hR
  linarith only [ht,hw.price,hb,hc,hd,(abs_le.mp h₈.2).1,(abs_le.mp h₉.2).1,
    (abs_le.mp hl').2,(abs_le.mp hr').2]

end
end KPZ.Comparison.Perturb
