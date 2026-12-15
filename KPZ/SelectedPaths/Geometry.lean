module

public import KPZ.SelectedPaths.Crossing

@[expose] public section

namespace KPZ.SelectedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω : Inputs} {u M a ε δ H p K : ℝ}
  {U : Ultrafilter ℕ} {C : ℕ → Setup}

def box (c : Setup) (B : ℝ) : Set Vertex := {v | |time c v| ≤ B ∧ |space c v| ≤ B}

def offset (c : Setup) (u : ℝ) (v : Vertex) := space c v - u*time c v

def tube (c : Setup) (u r L : ℝ) : Set Vertex := {v | |offset c u v-r| ≤ L}

def Rapid (c : Setup) (B M L d : ℝ) (ω : Inputs) :=
  ∃ a b, Trip c ω (box c B) a b d ∧ 16*L ≤ offset c M b-offset c M a

variable {L d B : ℝ} {i j x y : ℤ}

theorem Trip.distance {S : Set Vertex} {a b : Vertex} (h : Trip c ω S a b d) :
    |space c b-space c a| ≤ (↑(b.height-a.height):ℝ) := by
  have hl := h.ends.2.2.2
  have hd : (1:ℝ) ≤ c.f.drift := by exact_mod_cast c.drift
  rw [space,space,← sub_div,abs_div,abs_of_pos (by linarith : (0:ℝ) < 2*c.f.drift)]
  apply (div_le_self (abs_nonneg _) (by linarith)).trans
  exact_mod_cast hl

theorem Rapid.trim (h : Rapid c B M L d ω) (hp : Positive c ω)
    (hL : 1 ≤ L) (hu : 0 ≤ u) (hm : u ≤ M) :
    ∃ i j x y : ℤ, Trip c ω (box c B) (.site i x) (.site j y) d ∧
      12*L ≤ offset c u (.site j y) - offset c u (.site i x) := by
  obtain ⟨a,b,ht,he⟩ := h
  have ht' := Sharp.time_mono c ht.ends.2.2.1
  have h₀ : a.height+4 ≤ b.height := by
    have hh := ht.distance
    rw [Int.cast_sub] at hh
    unfold offset at he
    have hh' : (a.height:ℝ)+4 ≤ b.height := by
      linarith only [he,hh,hL,le_abs_self (space c b-space c a),
        mul_le_mul_of_nonneg_left ht' (hu.trans hm)]
    exact_mod_cast hh'
  let i := (a.height+1)/2
  let j := b.height/2
  have h₁ : a.height ≤ 2*i ∧ 2*i ≤ a.height+1 := by unfold i; omega
  have h₂ : 2*j ≤ b.height ∧ b.height ≤ 2*j+1 := by unfold j; omega
  obtain ⟨x,y,_,_,_,hl,ht,hr,hd⟩ := ht.panel h₁.1 (show i ≤ j by omega) h₂.1
  refine ⟨i,j,x,y,ht.mono (Set.Subset.refl _) (by
    linarith only [hd,hl.nonneg hp,hr.nonneg hp]),?_⟩
  have hx := hl.distance
  have hy := hr.distance
  simp only [show (Vertex.site i x).height = 2*i from rfl,
    show (Vertex.site j y).height = 2*j from rfl,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at hx hy
  have hu₀ := mul_le_mul_of_nonneg_left (Sharp.time_mono c hl.ends.2.2.1) hu
  have hu₁ := mul_le_mul_of_nonneg_left (Sharp.time_mono c hr.ends.2.2.1) hu
  have hu₂ := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr ht')
  unfold offset at *
  linarith only [he,hL,(abs_le.mp hx).2,(abs_le.mp hy).2,hu₀,hu₁,hu₂,
    (show 2*(i:ℝ) ≤ a.height+1 by exact_mod_cast h₁.2),
    (show (b.height:ℝ) ≤ 2*j+1 by exact_mod_cast h₂.2)]

theorem offset_le {x' : ℤ} (h : offset c u (.site i x) ≤ offset c u (.site i x')) : x ≤ x' := by
  have hd : 0 < (c.f.drift:ℝ) := by exact_mod_cast c.drift
  simpa only [offset,Sharp.time_site,Sharp.space_site,sub_le_sub_iff_right,
    div_le_div_iff_of_pos_right hd,Int.cast_le] using h

def Track (c : Setup) (ω : Inputs) (S : Set Vertex) (B u r L d : ℝ) (a b : Vertex) :=
  Trip c ω (S ∩ tube c u r L) a b d ∧ time c a ≤ -B ∧ B ≤ time c b

theorem splice {S : Set Vertex} {a b a' b' : Vertex} {r d₁ d₂ : ℝ}
    (hp : Positive c ω) (hL : 0 ≤ L) (hs : box c B ⊆ S)
    (ht : Trip c ω (box c B) (.site i x) (.site j y) d)
    (hx : r ≤ offset c u (.site i x)) (hx' : offset c u (.site i x) ≤ r+L)
    (hy : 12*L ≤ offset c u (.site j y)-offset c u (.site i x))
    (hl : Track c ω S B u (r+3*L) L d₁ a b)
    (hr : Track c ω S B u (r+8*L) L d₂ a' b') :
    Trip c ω S a b' (d+d₁+d₂) := by
  have hi := (abs_le.mp ht.ends.1.1).1
  have hj := (abs_le.mp ht.ends.2.1.1).2
  have hij : i ≤ j := by
    have hh := ht.ends.2.2.1
    simp only [Vertex.height] at hh
    omega
  obtain ⟨v,w,_,_,_,hl₁,hl₂,hl₃,hl₄⟩ := hl.1.panel
    ((Sharp.time_le_iff c).mp (hl.2.1.trans hi)) hij ((Sharp.time_le_iff c).mp (hj.trans hl.2.2))
  obtain ⟨v',w',_,_,_,hr₁,hr₂,hr₃,hr₄⟩ := hr.1.panel
    ((Sharp.time_le_iff c).mp (hr.2.1.trans hi)) hij ((Sharp.time_le_iff c).mp (hj.trans hr.2.2))
  have h₁ := abs_le.mp (Set.mem_ofPred.mp hl₂.ends.1.2)
  have h₂ := abs_le.mp (Set.mem_ofPred.mp hl₂.ends.2.1.2)
  have h₃ := abs_le.mp (Set.mem_ofPred.mp hr₂.ends.1.2)
  have h₄ := abs_le.mp (Set.mem_ofPred.mp hr₂.ends.2.1.2)
  have h₅ := ((ht.mono hs le_rfl).cross hp (hl₂.mono Set.inter_subset_left le_rfl)
    (offset_le (u := u) (c := c) (by linarith only [hL,hx',h₁]))
    (offset_le (u := u) (c := c) (by linarith only [hL,hx,hy,h₂]))).1
  have h₆ := (h₅.cross hp (hr₂.mono Set.inter_subset_left le_rfl)
    (offset_le (u := u) (c := c) (by linarith only [hL,h₁,h₃]))
    (offset_le (u := u) (c := c) (by linarith only [hL,hx,hy,h₄]))).2
  apply (((hl₁.mono Set.inter_subset_left le_rfl).append h₆).append
    (hr₃.mono Set.inter_subset_left le_rfl)).mono (Set.Subset.refl _)
  linarith only [hl₄,hr₄,hl₃.nonneg hp,hr₁.nonneg hp]

end
end KPZ.SelectedPaths
