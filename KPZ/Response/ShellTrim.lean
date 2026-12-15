module

public import KPZ.Response.ShellEnd

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

def Trimmed (g : Descent) (d : ComparisonData) (n : ℕ) (S : Set ℝ) (y : Input)
    (r : ℝ≥0) (B M a b : ℝ) (i : ℤ) (w : List Move) :=
  ∃ c e p q t, w = p++q++t ∧ c ≤ e ∧ Strip g d n S y r B M a c i p ∧
    Segment (read y c e) (endpoint i p) q ∧
    Strip g d n S y r B M e b (endpoint (endpoint i p) q) t

variable {g : Descent} {d : ComparisonData} {n : ℕ} {r : ℝ≥0}
    {a b c e B M : ℝ} {T : Set ℝ} {y : Input} {i : ℤ} {w p q t : List Move}

theorem Strip.times (h : Strip g d n (Band.cuts T) y r B M a b i w) :
    ∃ c ∈ Band.cuts T, ∃ e ∈ Band.cuts T, a ≤ c ∧ c ≤ e ∧ e ≤ b ∧
      b-a = g.K*(c-a) ∧ b-a = g.K*(b-e) := by
  have hk := g.positive
  have hc := Band.cut_mem h.left h.right g.K 1
  have he := Band.cut_mem h.left h.right g.K (g.K-1)
  rw [Range.cut,span h.time,Nat.cast_one,one_mul] at hc
  rw [Range.cut,span h.time,Nat.cast_sub hk,Nat.cast_one] at he
  let s := (b-a)/g.K
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr h.time) g.pos.le
  have h₁ : (g.K:ℝ)*s = b-a := mul_div_cancel₀ _ g.pos.ne'
  refine ⟨s+a,hc,(g.K-1:ℝ)*s+a,he,by linarith only [hs],?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right g.big hs]
  · linarith only [h₁,hs]
  · linarith only [h₁]
  rw [show b-(((g.K:ℝ)-1)*s+a) = s by linarith only [h₁]]
  exact h₁.symm

theorem Strip.trim (h : Strip g d n (Band.cuts T) y r B M a b i w)
    (hy : Test d (Band.cuts T) y r) (he : d.ε = g.ε)
    (hr : g.Ready d n B r) (hB : 0 ≤ B) (hm : 0 ≤ M) (hM : 24*d.budget B*16^d.γ ≤ M) :
    Trimmed g d (n+1) (Band.cuts T) y r B M a b i w := by
  obtain ⟨c,hc,e,hf,h₁,h₂,h₃,h₄,h₅⟩ := h.times
  have hs := hy.sampled
  obtain ⟨u,t,rfl,hu,ht⟩ := hs.split h.left h.right hf (h₁.trans h₂) h₃ h.path
  obtain ⟨p,q,rfl,hp,hq⟩ := hs.split h.left hf hc h₁ h₂ hu
  have hb := h.back hy he hr hB hm hM hf h₅ hu ht
  rw [endpoint_append] at ht hb
  rw [List.append_assoc] at h
  have ha := h.front hy he hr hB hm hM hc h₄ hp (hs.concat hc hf h.right h₂ h₃ hq ht)
  exact ⟨c,e,p,q,t,rfl,h₂,ha,hq,hb⟩

theorem Trimmed.succ (h : Trimmed g d n (Band.cuts T) y r B M a b i w)
    (hy : Test d (Band.cuts T) y r) (he : d.ε = g.ε)
    (hr : g.Ready d n B r) (hB : 0 ≤ B) (hm : 0 ≤ M) (hM : 24*d.budget B*16^d.γ ≤ M) :
    Trimmed g d (n+1) (Band.cuts T) y r B M a b i w := by
  obtain ⟨c,e,p,q,t,rfl,h₀,hp,hq,ht⟩ := h
  obtain ⟨u,hu,_,_,h₁,h₂,h₃,h₄,_⟩ := hp.times
  obtain ⟨_,_,v,hv,h₅,h₆,h₇,_,h₈⟩ := ht.times
  have hs := hy.sampled
  obtain ⟨f,k,rfl,hf,hk⟩ := hs.split hp.left hp.right hu h₁ (h₂.trans h₃) hp.path
  obtain ⟨m,s,rfl,hh,hl⟩ := hs.split ht.left ht.right hv (h₅.trans h₆) h₇ ht.path
  have hb := ht.back hy he hr hB hm hM hv h₈ hh hl
  have ha := hp.front hy he hr hB hm hM hu h₄ hf hk
  rw [endpoint_append] at hq hh hb
  have h₉ := hs.concat hu hp.right ht.left (h₂.trans h₃) h₀ hk hq
  have h₁₀ := hs.concat hu ht.left hv ((h₂.trans h₃).trans h₀) (h₅.trans h₆) h₉
    (g := m) (by rwa [endpoint_append])
  exact ⟨u,v,f,k++q++m,s,by simp only [List.append_assoc],
    (h₂.trans h₃).trans (h₀.trans (h₅.trans h₆)),ha,h₁₀,
    by simpa only [endpoint_append] using hb⟩

theorem all_trims (he : d.ε = g.ε) (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ∀ᶠ r : ℝ≥0 in atTop,
      ∀ {T y}, Test d (Band.cuts T) y r →
      ∀ {a b i w}, Optimal (Band.cuts T) y r B a b i w → (r:ℝ)/32 ≤ b-a →
      Trimmed g d (n+1) (Band.cuts T) y r B M a b i w := by
  obtain ⟨L,hL,hl⟩ := compact_cost hB (by norm_num : (0:ℝ) < 1/32)
  let M := max L (24*d.budget B*16^d.γ)
  have h₀ : L ≤ M := le_max_left _ _
  have h₁ := hL.trans_le h₀
  have hM : 24*d.budget B*16^d.γ ≤ M := le_max_right _ _
  refine ⟨M,h₁,?_⟩
  intro n
  induction n with
  | zero =>
    filter_upwards [hl,g.ready d 0 B] with r h hr T y hy a b i w hw ht
    have h₂ := (h hw.boxed.start hw.boxed.finish (by linarith only [ht] : 1/32*r ≤ b-a)).2
    have hs : Strip g d 0 (Band.cuts T) y r B M a b i w := by
      refine ⟨hw,?_,?_,?_⟩
      · simp only [Descent.low,Descent.fraction,pow_zero]
        linarith only [ht]
      · simpa [Descent.high,Descent.fraction] using hw.toWide.span
      · rw [pow_zero,mul_one]
        exact h₂.trans (mul_le_mul_of_nonneg_right h₀ (beta_pos _).le)
    exact hs.trim hy he hr hB.le h₁.le hM
  | succ n ih =>
    filter_upwards [ih,g.ready d (n+1) B] with r h hr T y hy a b i w hw ht
    exact (h hy hw ht).succ hy he hr hB.le h₁.le hM

end Shell

end Coordinates

end Response

end
end KPZ
