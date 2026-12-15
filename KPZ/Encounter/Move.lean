module

public import KPZ.Encounter.Diameter
public import KPZ.Response.AnnulusMotion

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration
open Response.Coordinates
open Response.Coordinates.Annulus

variable {S : Set ℝ} {J : Prizes} {a b N M : ℝ≥0} {A D W : ℝ} {x : ℤ}
    {y : Input} {R : ℕ}

theorem Eligible.near (he : Eligible J a N A x (timeline y)) (h : Sampled S y)
    (h₀ : 0 ∈ S) (ha : (a:ℝ) ∈ S) (hN : (N:ℝ) ∈ S) (ht : a ≤ N) :
    ∃ i w, (objective J N).Near y A i w ∧ Stop y a (J.site i) w x := by
  obtain ⟨_,i,hi,k,hk,hs⟩ := he
  obtain ⟨u,hu,hu',hsu⟩ := Segment.attained (h.reg.consistent 0 a) (h.depth _ h₀ _ ha _) hk
  obtain ⟨z,hz⟩ := freeEnd_exists (h.depth _ ha _ hN x)
  obtain ⟨v,hv,_,hsv⟩ := Segment.attained (h.reg.consistent _ _) (h.depth _ ha _ hN _) hz
  refine ⟨i,u++v,⟨⟨hi,h.concat h₀ ha hN a.coe_nonneg (NNReal.coe_le_coe.mpr ht) hu
    (by simp only [objective,hu']; exact hv),Set.mem_univ _⟩,?_⟩,u,v,rfl,hu,hu'⟩
  simp only [timeline,Coarse.Problem.total,objective,flatLevel,Band.earned,score_append,
    Nat.cast_add,hsu,hsv] at hs ⊢
  linarith only [hs]

theorem move_site (h : Sampled S y) (h₀ : 0 ∈ S) (ha : (a:ℝ) ∈ S)
    (hb : (b:ℝ) ∈ S) (hN : (N:ℝ) ∈ S) (ht : a ≤ N)
    (hba : 1 ≤ (a:ℝ)-b) (hA : A ≤ beta (duration b a))
    (hg : Global S N R D y) (hs : ∀ i ∈ J.indices, J.site i ∈ window 0 R)
    (he : Eligible J a N A x (timeline y)) :
    ∃ z, Eligible J b N A z (timeline y) ∧ |(x:ℝ)-z| ≤ D*spatialWidth (duration b a) := by
  obtain ⟨i,w,hw,hx⟩ := he.near h h₀ ha hN ht
  have ht' := NNReal.coe_le_coe.mpr ht
  have hb' : (b:ℝ) ≤ N := by linarith only [ht',hba]
  obtain ⟨p,q,rfl,hp,hq⟩ := h.split h₀ hN hb b.coe_nonneg hb' hw.1.2.1
  have hk : Stop y b (J.site i) (p++q) (endpoint (J.site i) p) := ⟨p,q,rfl,hp,rfl⟩
  refine ⟨_,?_,hg (hs i hw.1.1) hw hb ha b.coe_nonneg hba ht' hA hk hx⟩
  obtain ⟨B,hB⟩ := hp.exists
  obtain ⟨l,hl,hl'⟩ := score_above ((Reversal.score_threshold (h.depth _ h₀ _ hb (J.site i))).mpr
    ⟨B,p,hB,rfl,le_rfl⟩)
  refine ⟨he.1,i,hw.1.1,l,hl,?_⟩
  obtain ⟨C,hC⟩ := hq.exists
  have hs' : (score q:ℝ) ≤ flatLevel (endpoint (J.site i) p) (read y b N) :=
    Nat.cast_le.mpr (hC.le_best.trans ((h.depth _ hb _ hN _).le_seed C))
  have hh := hw.2
  simp only [timeline,objective,Coarse.Problem.total,Band.earned,score_append,Nat.cast_add] at hh ⊢
  linarith only [hh,hs',Nat.cast_le (α := ℝ) |>.mpr hl']

theorem narrow_move (h : Sampled S y) (h₀ : 0 ∈ S) (ha : (a:ℝ) ∈ S)
    (hb : (b:ℝ) ∈ S) (hN : (N:ℝ) ∈ S) (ht : a ≤ N)
    (hM : 1 ≤ M) (hl : (M:ℝ) ≤ (a:ℝ)-b) (hu : (a:ℝ)-b ≤ 2*M)
    (hA : A ≤ beta M) (hD : 0 ≤ D)
    (hg : Global S N R D y) (hs : ∀ i ∈ J.indices, J.site i ∈ window 0 R)
    (hc : Narrow J b N A W (timeline y)) :
    Narrow J a N A (W+4*D*spatialWidth M) (timeline y) := by
  have hm := zero_lt_one.trans_le hM
  have hm' := NNReal.coe_pos.mpr hm
  have hba : 1 ≤ (a:ℝ)-b := (show 1 ≤ (M:ℝ) by exact_mod_cast hM).trans hl
  have he := Comparison.Endpoint.span (show (b:ℝ) ≤ a by linarith only [hba])
  have h₁ : M ≤ duration b a := NNReal.coe_le_coe.mp (he.symm ▸ hl)
  have hw : spatialWidth (duration b a) ≤ 2*spatialWidth M := by
    have hh := (spatialWidth_ratio hm h₁).1
    rw [div_le_div_iff₀ (NNReal.coe_pos.mpr (hm.trans_le h₁))
      (spatialWidth_pos (hm.trans_le h₁))] at hh
    apply le_of_mul_le_mul_left _ hm'
    linarith only [hh,mul_le_mul_of_nonneg_left (he.trans_le hu) (spatialWidth_pos hm).le]
  have hg' {x : ℤ} := move_site (x := x) h h₀ ha hb hN ht hba (hA.trans (beta_mono hm h₁)) hg hs
  intro x z hx hz
  obtain ⟨x',hx',hx''⟩ := hg' hx
  obtain ⟨z',hz',hz''⟩ := hg' hz
  have hh := hc x' z' hx' hz'
  rw [abs_le] at hx'' hz'' hh ⊢
  constructor <;> linarith only [hx'',hz'',hh,mul_le_mul_of_nonneg_left hw hD]

end
end KPZ.Encounter
