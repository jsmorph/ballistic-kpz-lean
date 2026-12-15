module

public import KPZ.Response.CylinderCover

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

open Band

variable {r : ℝ≥0} {T : Set ℝ} {D A H L Z δ ρ a b W : ℝ}
  {B E : Box} {x z c : ℤ} {P : Prices} {y : Input}

def Positioned (P : Prices) (B : Box) (Z L : ℝ) (p q : History) (x : ℤ) : Prop :=
  ∃ i f g, Path p i f ∧ endpoint i f = x ∧ Path q x g ∧
    Near P (p++q) L i (f++g) ∧ inside B i (f++g) ∧ Z ≤ score (f++g)

def spread (P : Prices) (B : Box) (Z L W : ℝ) : Set (History × History) :=
  {p | ∃ x z, Positioned P B Z L p.1 p.2 x ∧ Positioned P B Z L p.1 p.2 z ∧
    W < |(x:ℝ)-z|}

def halves (y : Input) (E : Box) (r : ℝ≥0) (a : ℝ) : History × History :=
  (read y 0 a E,read y a r E)

def three (y : Input) (E : Box) (r : ℝ≥0) (a b : ℝ) : Triple :=
  (read y 0 a E,read y a b E,read y b r E)

def divided (P : Prices) (E : Box) (Z L : ℝ) (z : ℤ) (R : ℕ) : Set Triple :=
  {p | window z (2*R) ⊆ E ∧ p.2.1 ∈ strip (P.sub p.1 p.2.2) E Z L z R}

theorem Positioned.middle
    (hx : Positioned P B (speed*r - A*beta r) L (read y 0 a E) (read y a r E) x)
    (ha : Block T r a b) (hd : b-a ≤ δ*r) (h : Control T y r c D A H δ ρ)
    (hB : InBand B r c D) :
    ∃ u, Near (P.sub (read y 0 a E) (read y b r E)) (read y a b E) L x u ∧
      inside B x u ∧ speed*(b-a) - (A+2*H)*beta r ≤ score u ∧
      ∀ i, visits x u i → |(i:ℝ)-x| ≤ ρ*spatialWidth r := by
  rw [h.mesh.append ha.first ha.last ha.finish ha.order ha.hi] at hx
  obtain ⟨i,f,w,hf,rfl,hw,h₁,hi,hs⟩ := hx
  obtain ⟨u,g,rfl,hu,hg⟩ := hw.split
  rw [← List.append_assoc,← List.append_assoc] at h₁
  rw [← List.append_assoc] at hi hs
  have hp : Part y E r a b i f u g := ⟨hf,hu,hg⟩
  refine ⟨u,h₁.sub hf hu hg,hi.append.1.append.2,?_,h.confined ha hd hB hp hi hs⟩
  have hh := h.piece ha hB hp hi hs
  unfold earned at hh
  linarith only [hh]

theorem spread_divided (ha : Block T r a b) (hd : b-a ≤ δ*r)
    (h : Control T y r c D A H δ ρ) (hB : InBand B r c D) (hm : margin r B E)
    (hr : 0 < r) (hρ : 0 < ρ) (hρ' : 10*ρ ≤ 1) (hl : 1 ≤ ρ*spatialWidth r)
    (hw : 11*(ρ*spatialWidth r) ≤ W)
    (hs : halves y E r a ∈ spread P B (speed*r-A*beta r) L W) :
    ∃ j ∈ indices D ρ, three y E r a b ∈
      divided P E (speed*(b-a) - (A+2*H)*beta r) L (center r c ρ j) (radius r ρ) := by
  obtain ⟨x,z,hx,hz,hxz⟩ := hs
  obtain ⟨u,hu,hi,h₁,h₂⟩ := hx.middle ha hd h hB
  obtain ⟨v,hv,hj,_,h₃⟩ := hz.middle ha hd h hB
  obtain ⟨j,hj',hc⟩ := covered hρ hl (hB _ hi.start)
  obtain ⟨hm',hi',hj⟩ := covered_pair hρ' hr hl hm hi.start hc (hw.trans_lt hxz) h₂ h₃ hj
  exact ⟨j,hj',hm',⟨x,u,hu,hi',h₁⟩,z,v,hv,hj⟩

end Cylinder

end Coordinates

end Response

end
end KPZ
