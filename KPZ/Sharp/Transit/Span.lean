module

public import KPZ.Sharp.Transit.Strip

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}
  {r q x A B : ℝ}

def aligned (u : Fin g.rows) (i k : ℤ) (x : ℝ) :=
  k*g.σ = Choice.center u + (i+1/2 : ℝ)*g.s+x

structure Span (c : Setup) (u : Fin g.rows) (r : ℝ) (i : ℤ) (x q : ℝ)
    (ω : Inputs) (v w : Vertex) : Prop where
  left : AtWall c u r i ω v
  right : AtWall c u r (i+1) ω w
  begin_time : |time c v-(i+Choice.center u+g.s/2+x)| ≤ g.s/40
  end_time : |time c w-((i:ℝ)+1+Choice.center u-g.s/2+x)| ≤ g.s/40
  paid : Strip g c u (r+1) ω (labelAt c i v ω) (labelAt c (i+1) w ω) q

theorem span (hg : FrameAt g c) (hk : aligned u i k x) (hx : |x| ≤ (r-1)*g.s)
    (h : edge g c i k A B ω < q) (hq : q ≤ A) :
    ∃ v w, Span c u r i x q ω v w := by
  obtain ⟨v,w,e,p,he,hl⟩ := edge_realize h hq
  have hv := he.1.time_bound hg (he.2.2.2 _ List.mem_cons_self)
  have hw := he.2.1.time_bound hg (he.2.2.2 _ he.last)
  unfold aligned at hk
  rw [levelTime,hk,show (1-g.s)*i+(Choice.center u+((i:ℝ)+1/2)*g.s+x) =
    i+Choice.center u+g.s/2+x by ring] at hv
  rw [levelTime,hk,Int.cast_add,Int.cast_one,
    show (1-g.s)*(i+1)+(Choice.center u+((i:ℝ)+1/2)*g.s+x) =
      (i:ℝ)+1+Choice.center u-g.s/2+x by ring] at hw
  refine ⟨v,w,⟨he.1,?_⟩,⟨he.2.1,?_⟩,hv,hw,_,p,he.2.2.1,hl.le,?_⟩
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp hv,abs_le.mp hx,g.s_pos]
  · rw [Int.cast_add,Int.cast_one,abs_le]
    constructor <;> linarith only [abs_le.mp hw,abs_le.mp hx,g.s_pos]
  intro z hz
  obtain ⟨_,_,ht,hs⟩ := he.bounds hg hz
  have hy := he.2.2.2 z hz
  rw [band,ordinate,hk,abs_le] at hy
  rw [abs_le]
  constructor <;> linarith only [hy,mul_le_mul_of_nonneg_left ht g.s_pos.le,
    mul_le_mul_of_nonneg_left hs g.s_pos.le,abs_le.mp hx,
    mul_le_mul_of_nonneg_left g.s_le g.s_pos.le,g.s_pos]

theorem aligned_zero (u : Fin g.rows) : aligned u 0 u 0 := by
  rw [aligned,Choice.center,Int.cast_natCast,Int.cast_zero]
  ring

theorem primary_contact (hg : FrameAt g c) (u : Fin g.rows) (ω : Inputs) (i : ℤ) :
    AtWall c u 1 i ω (slotMark c (raw hg u false) i ω).point := by
  have ht := raw_time hg u false ω i
  rw [height_false] at ht
  exact ⟨raw_wall _ _ _ _,ht.trans (by linarith [g.s_pos])⟩

def arms (c : Setup) (g : Grid) (ω : Inputs) :=
  2*g.s*wallRate c 0 ω + 2*g.s*wallRate c 1 ω

theorem arms_nonneg (c : Setup) (g : Grid) (ω : Inputs) : 0 ≤ arms c g ω :=
  add_nonneg (mul_nonneg (by linarith [g.s_pos]) (wallRate_nonneg _ _ _))
    (mul_nonneg (by linarith [g.s_pos]) (wallRate_nonneg _ _ _))

theorem arms_small (c : Setup) (g : Grid) :
    Small c.Λ (arms c g) (200000000*g.s) := by
  have hp : 0 ≤ 2*g.s := by linarith [g.s_pos]
  apply ((small_mul (wallRate_small c 0) hp).add (small_mul (wallRate_small c 1) hp)).mono
  exact le_of_eq (by ring)

theorem linked (hg : FrameAt g c) (u : Fin g.rows) (h : edge g c 0 u A B ω < q)
    (hq : q ≤ A) :
    Strip g c u 2 ω (raw hg u false ω) (slotMark c (raw hg u false) 1 ω) (q+arms c g ω) := by
  obtain ⟨v,w,hs⟩ := span hg (aligned_zero u) (r := 1) (by simp) h hq
  have ht (i : ℤ) := abs_le.mp (raw_time hg u false ω i)
  have ht₀ := ht 0
  have ht₁ := ht 1
  have hl := abs_le.mp hs.begin_time
  have hr := abs_le.mp hs.end_time
  simp only [Int.cast_zero,Int.cast_one,height_false] at ht₀ ht₁ hl hr
  have h₁ := arm hg (by norm_num) (primary_contact hg u ω 0) hs.left
    (by linarith only [ht₀,hl,g.s_pos])
  have h₂ := arm hg (by norm_num) hs.right (primary_contact hg u ω 1)
    (by linarith only [ht₁,hr,g.s_pos])
  have he := (h₁.append hs.paid).append h₂
  rw [zero_add,← raw_on_wall,← raw_on_wall,slotMark_zero,show (1:ℝ)+1 = 2 by norm_num] at he
  convert he using 1
  unfold arms
  ring

end
end KPZ.Sharp.Transit
