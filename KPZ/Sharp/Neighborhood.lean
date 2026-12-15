module

public import KPZ.Sharp.EdgeLocal

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower ProbabilityTheory

variable {g : Grid} {c : Setup} {i j k : ℤ} {x : Point}

def neighborhood (g : Grid) (c : Setup) (i k : ℤ) :=
  {x | |time c (origin x)-levelTime g i k| ≤ 300 ∧ |ordinate g c (origin x)-k*g.σ| ≤ 300}

theorem origin_add (x y : Point) : origin (x+y) = (origin x).shift y := rfl

theorem origin_small (g : Grid) (h : x ∈ box c.f 0 200) :
    |time c (origin x)| ≤ 200 ∧ |ordinate g c (origin x)| ≤ 250 := by
  have hx : |time c (origin x)| ≤ 200 ∧ |space c (origin x)| ≤ 200 := by
    simp only [box,Set.mem_ofPred_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,Nat.cast_ofNat] at h
    rw [origin,time_site,space_site,abs_div,abs_div,abs_of_pos c.scale.drift_real,
      abs_of_nonneg (Nat.cast_nonneg c.f.layers : 0 ≤ (c.f.layers:ℝ)),
      div_le_iff₀ (Nat.cast_pos.mpr c.layers),div_le_iff₀ c.scale.drift_real]
    exact_mod_cast h
  refine ⟨hx.1,?_⟩
  have ha : |along c (origin x)| ≤ 200 := by
    rw [along,abs_le]
    constructor <;> linarith only [abs_le.mp hx.1,abs_le.mp hx.2]
  have hb := mul_le_mul_of_nonneg_left ha g.s_pos.le
  rw [← abs_of_pos g.s_pos,← abs_mul,abs_of_pos g.s_pos] at hb
  rw [ordinate,across,abs_le]
  constructor <;> linarith only [abs_le.mp hx.1,abs_le.mp hx.2,abs_le.mp hb,g.s_le]

theorem turns_near (g : Grid) (i k : ℤ) (a : Fin g.rows) :
    |(i:ℝ)+turns g i (k+a)-levelTime g i k| ≤ 1 := by
  have ht := congrArg (fun y : ℤ => (y:ℝ)*g.σ) (unravel g i (k+a))
  simp only [Int.cast_add,Int.cast_natCast,add_mul,row_mul] at ht
  rw [levelTime,abs_le]
  constructor <;> linarith only [phase_bounds a,phase_bounds (phase g i (k+a)),ht]

theorem near_shift (hg : FrameAt g c) (i k : ℤ) (a : Fin g.rows) (hx : x ∈ box c.f 0 200) :
    x + c.base (tile i (turns g i (k+a))) + move g c a ∈ neighborhood g c i k := by
  have ht := abs_le.mp (turns_near g i k a)
  obtain ⟨hu,hv⟩ := origin_small g hx
  rw [neighborhood,Set.mem_ofPred_eq,origin_add,origin_add,time_shift,
    (shift_coords _ _ _ _).1,hg.move_ordinate,shift_ordinate,levelTime,
    abs_le,abs_le]
  simp only [move,Int.cast_zero,zero_div,add_zero,Int.cast_natCast,levelTime] at ht ⊢
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
    linarith only [ht,abs_le.mp hu,abs_le.mp hv,phase_bounds a]

theorem field_uses (hg : FrameAt g c) (i k : ℤ) (A B : ℝ) :
    Uses (neighborhood g c i k) (field g c i k A B) := by
  intro ω η he
  unfold field
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [roll,roll,edge_phase g c i (k+a),edge_phase g c i (k+a) _ _ (Road.shift _ η)]
  apply edge_uses hg
  exact fun x hx => he _ (near_shift hg i k a hx)

theorem near_disjoint (g : Grid) (c : Setup) (k : ℤ) (h : 1000 < |i-j|) :
    Disjoint (neighborhood g c i k) (neighborhood g c j k) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hh : 1000 < |(i:ℝ)-j| := by exact_mod_cast h
  have hm := mul_lt_mul_of_pos_left hh g.remaining
  rw [← abs_of_pos g.remaining,← abs_mul,abs_of_pos g.remaining,mul_sub] at hm
  have hl := abs_le.mp hx.1
  have hr := abs_le.mp hy.1
  unfold levelTime at hl hr
  rcases lt_abs.mp hm with hp|hp <;> linarith only [hl,hr,hp,g.s_le]

theorem field_indep (hg : FrameAt g c) (k : ℤ) (A B : ℝ) (h : 1000 < |i-j|) :
    IndepFun (field g c i k A B) (field g c j k A B) (inputs c.Λ) :=
  (field_uses hg _ _ _ _).independent (field_uses hg _ _ _ _) (field_measurable _ _ _ _ _ _)
    (field_measurable _ _ _ _ _ _) (near_disjoint _ _ _ h) _

end
end KPZ.Sharp
