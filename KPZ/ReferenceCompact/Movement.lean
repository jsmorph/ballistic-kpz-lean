module

public import KPZ.ReferenceCompact.Reflect

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}

theorem Valid.time (h : Valid K X a₀ b₀ i j) (h' : Valid K X a₀ b₁ i j)
    (hD : 1 ≤ D) (hD' : D ≤ K*X)
    (hr : 2*|(b₁:ℝ)-b₀| ≤ D^3) (hu : 1 ≤ u) :
    Except field (38*exp (-u)) (fun z =>
      |arc a₀ b₀ i j z - arc a₀ b₁ i j z| ≤ margin K*u^3*D) := by
  have hc := margin_pos (Window.big h)
  have hv := zero_lt_one.trans_le hu
  have aux {b c : ℤ} (h : Valid K X a₀ b i j) (h' : Valid K X a₀ c i j)
      (hbc : b < c) (hr : 2*((c:ℝ)-b) ≤ D^3) :
      Except field (38*exp (-u)) (fun z =>
        |arc a₀ c i j z - arc a₀ b i j z| ≤ margin K*u^3*D) := by
    let d := (2*((c:ℝ)-b))^(1/3:ℝ)
    have hs : (b:ℝ)+1 ≤ c := by exact_mod_cast (show b+1 ≤ c by omega)
    have hd : 1 ≤ d := Real.one_le_rpow (by linarith) (by norm_num)
    have he : d^3 = 2*((c:ℝ)-b) := by
      unfold d
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ 2*((c:ℝ)-b))]
      norm_num
    have hl : d ≤ D := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by linarith only [hD])
      rwa [he]
    apply (h.later h' hbc.le hd (hl.trans hD') he hu).imp
    exact fun _ hz => hz.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  rcases lt_trichotomy b₀ b₁ with hl|he|hl
  · apply (aux h h' hl (by rwa [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hl.le))] at hr)).imp
    intro _ hz
    rwa [abs_sub_comm]
  · subst b₁
    have hd := zero_lt_one.trans_le hD
    refine (Except.of_ae (Eventually.of_forall fun z =>
      (show |arc a₀ b₀ i j z - arc a₀ b₀ i j z| ≤ margin K*u^3*D by
        rw [sub_self,abs_zero];positivity))).mono (by positivity)
  exact aux h' h hl (by rwa [abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hl.le))] at hr)

theorem Valid.last (h : Valid K X a₀ b₀ i j) (h' : Valid K X a₀ b₁ i k)
    (hD : 1 ≤ D) (hD' : D ≤ K*X)
    (hr : 2*|(b₁:ℝ)-b₀| ≤ D^3) (hk : |(k:ℝ)-j| ≤ D^2)
    (hv : Valid K X a₀ b₁ i j) (hu : 1 ≤ u) :
    Except field (66*exp (-u)) (fun z =>
      |arc a₀ b₀ i j z - arc a₀ b₁ i k z| ≤ 2*margin K*u^3*D) := by
  rw [show 66*exp (-u) = 38*exp (-u)+28*exp (-u) by ring]
  apply ((h.time hv hD hD' hr hu).and (hv.right h' hD hD' hk hu)).imp
  rintro z ⟨h₁,h₂⟩
  apply le_trans (abs_sub_le _ (arc a₀ b₁ i j z) _)
  linarith only [h₁,h₂]

theorem Valid.first (h : Valid K X a₀ b₀ i j) (h' : Valid K X a₁ b₀ k j)
    (hD : 1 ≤ D) (hD' : D ≤ K*X)
    (hr : 2*|(a₁:ℝ)-a₀| ≤ D^3) (hk : |(k:ℝ)-i| ≤ D^2)
    (hv : Valid K X a₁ b₀ i j) (hu : 1 ≤ u) :
    Except field (70*exp (-u)) (fun z =>
      |arc a₀ b₀ i j z - arc a₁ b₀ k j z| ≤ (2*margin K+4)*u^3*D) := by
  have he := (reversed h).last (reversed h') hD hD'
    (by simpa only [Int.cast_neg,neg_sub_neg,abs_sub_comm (a₀:ℝ)] using hr)
    (by simpa only [Int.cast_neg,neg_sub_neg,abs_sub_comm (i:ℝ)] using hk)
    (reversed hv) hu
  have hh := (he.pull rotate_law).and ((entry_bound a₀ i u).and (entry_bound a₁ k u))
  rw [show 70*exp (-u) = 66*exp (-u)+(2*exp (-u)+2*exp (-u)) by ring]
  apply hh.imp
  rintro z ⟨ha,hb,hc⟩
  have hh : u ≤ u^3*D := (le_self_pow₀ hu (by decide : (3:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_right (by have := zero_lt_one.trans_le hu;positivity) hD)
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith only [ha,hb,hc,hh,dual h z,dual h' z]

end
end KPZ.ReferenceCompact
