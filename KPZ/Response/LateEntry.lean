module

public import KPZ.Response.LateSeam

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

open Coordinates Annulus Band Comparison.Endpoint Comparison.Shape Comparison.Motion

/-- Bounds used to replace the initial segment of a path at time n. -/
structure Entry (S : Set ℝ) (n N : ℝ≥0) (R : ℕ) (H E : ℝ) (y : Input) : Prop
    extends Sampled S y where
  start : 0 ∈ S
  cut : (n:ℝ) ∈ S
  finish : (N:ℝ) ∈ S
  unit : 1 ≤ n
  time : n ≤ N
  fits : (R:ℝ) ≤ H
  bound : Window n H E (read y 0 n)
  near : ∀ ⦃J : Prizes⦄ ⦃i : ℤ⦄ ⦃w : List Move⦄ ⦃L : ℝ⦄, J.site i ∈ KPZ.window 0 R →
    (objective J N).Near y L i w → L ≤ beta n →
      ∀ ⦃k : ℤ⦄, Stop y n (J.site i) w k → |(k:ℝ)| ≤ H

variable {S T : Set ℝ} {y : Input} {n N : ℝ≥0} {R : ℕ} {H E L D : ℝ}
    {J : Prizes} {i j x : ℤ} {w p q : List Move}

theorem start_le (hx : x ∈ window 0 R) : |(x:ℝ)| ≤ R := by
  rw [mem_window,sub_zero] at hx
  have h := Int.ofNat_le.mpr hx
  rw [Int.natCast_natAbs] at h
  exact_mod_cast h

theorem entry (hy : Sampled S y) (h₀ : 0 ∈ S) (hn : (n:ℝ) ∈ S) (hN : (N:ℝ) ∈ S)
    (h₁ : 1 ≤ n) (ht : n ≤ N) (hH : (R:ℝ) + D*spatialWidth n ≤ H)
    (hD : 0 ≤ D) (hw : Window n H E (read y 0 n)) (hm : Global T N R D y)
    (h₀' : 0 ∈ T) (hn' : (n:ℝ) ∈ T) : Entry S n N R H E y := by
  have hd := mul_nonneg hD (spatialWidth_pos (zero_lt_one.trans_le h₁)).le
  refine ⟨hy,h₀,hn,hN,h₁,ht,(le_add_of_nonneg_right hd).trans hH,hw,?_⟩
  intro J i w L hi hw hL k hk
  have he : Stop y 0 (J.site i) w (J.site i) := by
    refine ⟨[],w,rfl,Eventually.of_forall fun B => ?_,rfl⟩
    have he := congrArg List.length (hy.mesh.append h₀ h₀ h₀ le_rfl le_rfl B)
    rw [List.length_append] at he
    rw [List.length_eq_zero_iff.mp (show (read y 0 0 B).length = 0 by omega)]
    exact .nil _
  have hs : Intervals.duration 0 n = n := by rw [← NNReal.coe_inj,span n.coe_nonneg,sub_zero]
  have hg := hm hi hw h₀' hn' le_rfl (by rw [sub_zero]; exact_mod_cast h₁)
    (NNReal.coe_le_coe.mpr ht) (by rwa [hs]) he hk
  rw [hs] at hg
  rw [show (k:ℝ) = (J.site i:ℝ)+((k:ℝ)-J.site i) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (start_le hi) hg).trans hH)

theorem Entry.change (h : Entry S n N R H E y) (hi : J.site i ∈ window 0 R)
    (hw : (objective J N).Near y L i (p++q)) (hl : L ≤ beta n)
    (hp : Segment (read y 0 n) (J.site i) p) (hx : x ∈ window 0 R) :
    ∃ f, Segment (read y 0 n) x f ∧ endpoint x f = endpoint (J.site i) p ∧
      (score p:ℝ) ≤ score f + 2*E := by
  have he := h.near hi hw hl ⟨p,q,rfl,hp,rfl⟩
  have hs : Intervals.duration 0 n = n := by rw [← NNReal.coe_inj,span n.coe_nonneg,sub_zero]
  obtain ⟨hr,h₁⟩ := h.bound x _ ((start_le hx).trans h.fits) he
  have h₂ := (h.bound (J.site i) _ ((start_le hi).trans h.fits) he).2
  obtain ⟨f,hf,hf',hf''⟩ := h.best h.start h.cut n.coe_nonneg hr
  have h₃ := (h.cost h.start h.cut n.coe_nonneg hp rfl).2
  rw [hs,earned] at hf'' h₃
  exact ⟨f,hf,hf',by linarith only [h₃,hf'',abs_le.mp h₁,abs_le.mp h₂]⟩

theorem Entry.free (h : Entry S n N R H E y) (hx : x ∈ window 0 R) :
    (seed 0 (read y 0 N):ℝ) ≤ seed x (read y 0 N) + 2*E := by
  let J := (Experiment.pair 0 0).A
  obtain ⟨i,w,hw,he⟩ := (h.valid h.start h.finish N.coe_nonneg J).2
  have hi : J.site i = 0 := by
    have h₀ := hw.1
    simpa [objective,J,Experiment.pair,Experiment.A] using h₀
  have hu : (objective J N).Near y 0 i w := ⟨hw,by simp [he]⟩
  have hh := near_free hu
  rw [hi,add_zero] at hh
  obtain ⟨p,q,rfl,hp,hq⟩ := h.split h.start h.finish h.cut n.coe_nonneg
    (NNReal.coe_le_coe.mpr h.time) (show Segment _ (J.site i) w from hw.2.1)
  obtain ⟨f,hf,hf',hh'⟩ := h.change (by rw [hi]; simp [mem_window]) hu (beta_pos n).le hp hx
  have h₁ := h.concat h.start h.cut h.finish n.coe_nonneg (NNReal.coe_le_coe.mpr h.time)
    hf (g := q) (by rwa [hf'])
  have h₂ := (h.cost h.start h.finish N.coe_nonneg h₁ rfl).2
  have h₃ := score0_le_seed (h.depth _ h.start _ h.finish x) (endpoint x (f++q))
  simp only [Q0,span N.coe_nonneg,sub_zero,earned,score_append,Nat.cast_add] at h₂ hh
  linarith only [h₂,h₃,hh,hh']

theorem Entry.replace (h : Entry S n N R H E y) (hi : J.site i ∈ window 0 R)
    (hw : (objective J N).Near y L i (p++q)) (hl : L ≤ beta n)
    (hp : Segment (read y 0 n) (J.site i) p) {A : ℝ} (hA : 4*E+L ≤ A) :
    ∃ f, Segment (read y 0 n) 0 f ∧ endpoint 0 f = endpoint (J.site i) p ∧
      Segment (read y 0 N) 0 (f++q) ∧ High N A (timeline y) (f++q) := by
  have ht := NNReal.coe_le_coe.mpr h.time
  obtain ⟨u,v,he,hu,hv⟩ := h.split h.start h.finish h.cut n.coe_nonneg ht
    (show Segment _ (J.site i) (p++q) from hw.1.2.1)
  obtain ⟨_,hp',hu'⟩ := (hp.and hu).exists
  obtain ⟨rfl,rfl⟩ := matching_prefix hp' hu' he
  obtain ⟨f,hf,hf',hs⟩ := h.change hi hw hl hp (x := 0) (by simp [mem_window])
  refine ⟨f,hf,hf',h.concat h.start h.cut h.finish n.coe_nonneg ht hf (by rwa [hf']),?_⟩
  have hh := near_free hw
  simp only [High,timeline,score_append,Nat.cast_add] at hh ⊢
  linarith only [hh,h.free hi,hs,hA]

end Late

end Response

end
end KPZ
