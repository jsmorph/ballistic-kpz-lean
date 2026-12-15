module

public import KPZ.Response.CylinderStrip
public import KPZ.Response.ShellAngles
public import KPZ.Response.BandRange

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Cylinder

open Exposure
open scoped ENNReal

open Calibration Fields Diameter
open Ramp (Prices)

open Band Comparison.Shape
open Comparison.Endpoint (Except)

variable {T : Set ℝ} {r : ℝ≥0} {c x : ℤ} {y : Input} {B E : Box}
  {D A H ε δ ρ a b : ℝ} {w : List Move}

def InBand (B : Box) (r : ℝ≥0) (c : ℤ) (D : ℝ) : Prop :=
  ∀ x ∈ B, |(x:ℝ)-c| ≤ D*spatialWidth r

structure Control (T : Set ℝ) (y : Input) (r : ℝ≥0) (c : ℤ) (D A H δ ρ : ℝ) : Prop where
  mesh : Mesh T y
  upper : ∀ ⦃a b⦄, a ∈ T → b ∈ T → 0 ≤ a → a ≤ b → b ≤ r →
    ∀ ⦃B E x w⦄, InBand B r c D → Path (read y a b E) x w → inside B x w →
      earned a b w ≤ H*beta r
  motion : ∀ ⦃a b⦄, a ∈ T → b ∈ T → 0 ≤ a → a ≤ b → b ≤ r → b-a ≤ δ*r →
    ∀ ⦃B E x w⦄, InBand B r c D → Path (read y a b E) x w → inside B x w →
      -(A+2*H)*beta r ≤ earned a b w → |(endpoint x w:ℝ)-x| ≤ ρ*spatialWidth r

theorem control (hy : Mesh T y) (h : precise T 0 r c D (H*beta r) y)
    (hH : 0 ≤ H) (hρ : 0 < ρ) (hr : 0 < r)
    (hf : ∀ ⦃v : ℝ⦄, ρ*spatialWidth r ≤ |v| →
      (2*(A+3*H+1))*beta r ≤ bill (1/2) (δ*r) v) :
    Control T y r c D A H δ ρ := by
  refine ⟨hy,?_,?_⟩
  · intro a b ha hb hu hab ht B E x w hB hw hi
    rcases hab.eq_or_lt with rfl|hab
    · rw [hy.empty ha] at hw
      cases hw
      simpa [earned,score] using mul_nonneg hH (beta_pos r).le
    have he := h _ ha _ hb hu hab (by simpa) x (hB _ hi.start) E w hw
    linarith only [he,cone_half.bill_nonneg (sub_nonneg.mpr hab.le) (disp w)]
  intro a b ha hb hu hab ht hd B E x w hB hw hi hz
  rcases hab.eq_or_lt with rfl|hab
  · rw [hy.empty ha] at hw
    cases hw
    simpa [endpoint] using (mul_pos hρ (spatialWidth_pos hr)).le
  rw [displacement,travel]
  by_contra! hh
  have he := h _ ha _ hb hu hab (by simpa) x (hB _ hi.start) E w hw
  have hg := (hf hh.le).trans (cone_half.bill_decreasing (sub_pos.mpr hab) hd _)
  linarith only [he,hg,hz,beta_pos r]

theorem control_probability (hD : 0 ≤ D) (A : ℝ) (hρ : 0 < ρ) (he : 0 < ε) :
    ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ r : ℝ≥0 in atTop,
      ∀ c : ℤ, ∀ T : Set ℝ, T.Countable →
        Except law ε (fun y => Control (Band.cuts T) y r c D A H δ ρ) := by
  obtain ⟨C,p,hC,hp,h⟩ := precise_bound hD
  have he' := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at he'
  obtain ⟨u,hu,hu'⟩ := ((eventually_ge_atTop 1).and (he'.eventually_le_const he)).exists
  have hC' := zero_lt_one.trans_le hC
  have hu₀ := zero_lt_one.trans_le hu
  let H := C*u^p
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨δ,hδ,hδ',hf⟩ := Shell.fast_cost (2*(A+3*H+1)) hρ
  refine ⟨H,δ,hH,hδ,hδ',?_⟩
  filter_upwards [hf,eventually_ge_atTop 1] with r h₁ hr c T hT
  apply ((h (Band.cuts T) (cuts_countable hT) r hr u hu 0 c).mono hu').eventually
  filter_upwards [mesh_ae hT] with _ hy hp
  exact control hy hp hH.le hρ (zero_lt_one.trans_le hr) h₁

structure Block (T : Set ℝ) (r : ℝ≥0) (a b : ℝ) : Prop where
  start : (0:ℝ) ∈ T
  finish : (r:ℝ) ∈ T
  first : a ∈ T
  last : b ∈ T
  lo : 0 ≤ a
  order : a ≤ b
  hi : b ≤ r

structure Part (y : Input) (E : Box) (r : ℝ≥0) (a b : ℝ)
    (x : ℤ) (f u g : List Move) : Prop where
  front : Path (read y 0 a E) x f
  middle : Path (read y a b E) (endpoint x f) u
  back : Path (read y b r E) (endpoint (endpoint x f) u) g

variable {f u g : List Move}

theorem Control.piece (h : Control T y r c D A H δ ρ) (ha : Block T r a b)
    (hB : InBand B r c D) (hp : Part y E r a b x f u g) (hi : inside B x (f++u++g))
    (hs : speed*r-A*beta r ≤ score (f++u++g)) :
    -(A+2*H)*beta r ≤ earned a b u := by
  have h₁ := h.upper ha.start ha.first le_rfl ha.lo (ha.order.trans ha.hi)
    hB hp.front hi.append.1.append.1
  have h₂ : inside B (endpoint (endpoint x f) u) g := by
    rw [← endpoint_append]
    exact hi.append.2
  have h₃ := h.upper ha.last ha.finish (ha.lo.trans ha.order) ha.hi le_rfl hB hp.back h₂
  simp only [earned,score_append,Nat.cast_add] at h₁ h₃ hs ⊢
  linarith only [h₁,h₃,hs]

theorem Control.confined (h : Control T y r c D A H δ ρ) (ha : Block T r a b)
    (hd : b-a ≤ δ*r) (hB : InBand B r c D) (hp : Part y E r a b x f u g)
    (hi : inside B x (f++u++g)) (hs : speed*r-A*beta r ≤ score (f++u++g)) :
    ∀ z, visits (endpoint x f) u z → |(z:ℝ)-endpoint x f| ≤ ρ*spatialWidth r := by
  rintro z ⟨v,w,rfl,rfl⟩
  obtain ⟨s,hs',hl,hu,hv,hw⟩ := h.mesh.cut_path ha.first ha.last ha.order hp.middle
  have ht : Block T r a s :=
    ⟨ha.start,ha.finish,ha.first,hs',ha.lo,hl,hu.trans ha.hi⟩
  have h₁ := h.mesh.append hs' ha.last ha.finish hu ha.hi E
  rw [List.append_assoc f,List.append_assoc v] at hi hs
  rw [← List.append_assoc f v] at hi hs
  have he : Part y E r a s x f v (w++g) := by
    refine ⟨hp.front,hv,?_⟩
    rw [h₁]
    apply hw.append
    have hh := hp.back
    rw [endpoint_append] at hh
    exact hh
  apply h.motion ha.first hs' ha.lo hl ht.hi (le_trans (sub_le_sub_right hu _) hd)
    hB hv hi.append.1.append.2
  exact h.piece ht hB he hi hs

end Cylinder

end Coordinates

end Response

end
end KPZ
