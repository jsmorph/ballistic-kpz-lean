module

public import KPZ.Road.Sort

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

def Frame.line (f : Frame) (a : Point) (i : ℤ) :=
  f.slope*((i:ℝ)-a.1)+a.2

def Frame.Around (f : Frame) (a : Point) (i : ℤ) (p : Point) : Prop :=
  |(p.1:ℝ)-i| ≤ 10*f.time ∧ |(p.2:ℝ)-f.line a i| ≤ 10*f.space

variable {f g : Frame} {a : Point} {j i : ℤ} {m : ℕ} {D : ℝ}

theorem Frame.near_around {p : Point} (h : f.Near (i-a.1) p) :
    f.Around a i (p+a) := by
  simp only [Near,Int.cast_sub] at h
  simp only [Around,line,Prod.fst_add,Prod.snd_add,Int.cast_add,add_sub_add_right_eq_sub]
  rw [show (p.1:ℝ)+a.1-i = p.1-((i:ℝ)-a.1) by ring]
  exact h

theorem Rule.atPoint_tracks (r : Rule f) (a : Point) (ω : Inputs) (i : ℤ) :
    |(((r.atPoint a).site ω i):ℝ)-f.line a i| ≤ f.radius := by
  simp only [atPoint,Frame.line,Int.cast_add,add_sub_add_right_eq_sub,← Int.cast_sub]
  exact r.tracks _ _

theorem Rule.atPoint_local (r : Rule f) (a : Point) (ω ω' : Inputs) (i : ℤ)
    (h : ∀ p, f.Around a i p → f.Around a (i+1) p → Agree ω ω' p) :
    (r.atPoint a).site ω i = (r.atPoint a).site ω' i ∧
      (r.atPoint a).site ω (i+1) = (r.atPoint a).site ω' (i+1) := by
  have he := r.locality (shift a ω) (shift a ω') (i-a.1) (fun p hp => by
    rw [agree_shift]
    apply h _ (Frame.near_around hp.1)
    apply Frame.near_around
    rw [show i+1-a.1 = i-a.1+1 by omega]
    exact hp.2)
  simp only [atPoint,show i+1-a.1 = i-a.1+1 by omega,he,and_self]

theorem Rule.atPoint_fits (r : Rule f) {a : Point} (ht : f.time ≤ g.time)
    (hr : f.radius+D ≤ g.radius) (hs : 10*f.space+D ≤ 10*g.space)
    (hl : ∀ i : ℤ, j ≤ i → i ≤ j+m → |f.line a i - g.slope*i| ≤ D) :
    (r.atPoint a).Fits g j m := by
  constructor
  · intro ω i hi hi'
    exact (abs_sub_le _ (f.line a i) _).trans
      ((add_le_add (r.atPoint_tracks _ _ _) (hl _ hi hi')).trans hr)
  · intro ω ω' i hi hi' h
    have hx {q : ℤ} {p : Point} (hq : j ≤ q) (hq' : q ≤ j+m)
        (hh : f.Around a q p) : g.Near q p :=
      ⟨hh.1.trans (by linarith),(abs_sub_le _ (f.line a q) _).trans
        ((add_le_add hh.2 (hl _ hq hq')).trans hs)⟩
    exact r.atPoint_local _ ω ω' i fun p hp hq =>
      h p ⟨hx hi hi'.le hp,hx (by omega) (by omega) hq⟩

def Frame.anchor (f : Frame) (j : ℤ) : Point := (j,⌊f.slope*j⌋)

theorem Frame.anchor_err (f : Frame) (j : ℤ) :
    |((f.anchor j).2:ℝ)-f.slope*j| ≤ 1 := by
  rw [anchor,abs_le]
  constructor <;> linarith [Int.floor_le (f.slope*j),Int.lt_floor_add_one (f.slope*j)]

theorem Frame.anchor_zero (f : Frame) : f.anchor 0 = 0 := by ext <;> simp [anchor]

theorem Frame.anchor_period (h : f.slope * f.layers = f.drift) : f.anchor f.layers = f.period := by
  simp [anchor,h,period]

def Rule.anchorSite (r : Rule f) (g : Frame) (j : ℤ) (ω : Inputs) :=
  (r.atPoint (g.anchor j)).site ω j

theorem Rule.anchorSite_period (r : Rule f) (h : g.slope*g.layers = g.drift) (ω : Inputs) :
    r.anchorSite g g.layers ω = r.anchorSite g 0 (shift g.period ω) + g.drift := by
  simp [anchorSite,Frame.anchor_period h,Frame.anchor_zero,atPoint,Frame.period]

end
end KPZ.Road
