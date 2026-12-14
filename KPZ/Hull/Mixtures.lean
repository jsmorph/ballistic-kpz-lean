module

public import KPZ.Hull.Reflection

@[expose] public section

namespace KPZ.Hull

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests ProbabilityTheory

def Controlled {c : Setup} {P t r : ℕ} (a : Strategy c P t r) (M : ℝ) :=
  Tail (inputs c.Λ) (fun ω => |a.q ω|) M

def inflation (M : ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => 4*(inflation M m + M)

variable {c : Setup} {P t r s d : ℕ} {x y : ℝ × ℝ} {M N ε : ℝ}
  {a : Strategy c P t r} {b : Strategy c P s d}

theorem inflation_nonneg (hM : 0 ≤ M) (m : ℕ) : 0 ≤ inflation M m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [inflation]; positivity

theorem Controlled.append (ha : Controlled a M) (hb : Controlled b N) :
    Controlled (a.append b) (4*(M+N)) := by
  have h : Tail (inputs c.Λ) (fun ω => |adapt c t a.j b.q ω|) N := by
    intro u hu
    have hm : MeasurableSet {q : ℝ | u ≤ |q|} := by
      simpa only [Real.norm_eq_abs,id_eq] using measurableSet_le (measurable_const (a := u))
        (measurable_id (α := ℝ)).norm
    have he := congrArg ENNReal.toReal ((a.next_q b).measure_mem_eq hm)
    exact he.le.trans (hb _ hu)
  exact ((show Tail _ _ _ from ha).add h).mono (fun _ => abs_add_le _ _)

theorem Controlled.runs (ha : Controlled a M) (m : ℕ) :
    Controlled (a.runs m) (inflation M m) := by
  induction m with
  | zero =>
    intro u hu
    simp [Strategy.runs,Strategy.empty,inflation,hu.not_ge]
  | succ m ih => exact ih.append ha

theorem Realizes.runs (ha : Realizes a x ε M) (m : ℕ) :
    Realizes (a.runs m) x ε (inflation M m) := by
  refine ⟨Controlled.runs ha.tail m,?_,?_,?_⟩
  · rw [Strategy.runs_meanJ,Nat.cast_mul,mul_comm (t:ℝ),← mul_assoc,mul_comm x.1,
      mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]
    exact (mul_le_mul_of_nonneg_left ha.velocity (Nat.cast_nonneg m)).trans_eq (by ring)
  · rw [Strategy.runs_meanQ,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left ha.price (Nat.cast_nonneg m)).trans_eq (by ring)
  rw [Strategy.runs_meanE,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left ha.error (Nat.cast_nonneg m)).trans_eq (by ring)

theorem Realizes.append {z : ℝ × ℝ} (ha : Realizes a x ε M) (hb : Realizes b y ε N)
    (h₁ : z.1*(t+s:ℝ) = x.1*t+y.1*s) (h₂ : z.2*(t+s:ℝ) = x.2*t+y.2*s) :
    Realizes (a.append b) z ε (4*(M+N)) := by
  refine ⟨Controlled.append ha.tail hb.tail,?_,?_,?_⟩
  · rw [Strategy.append_meanJ,Nat.cast_add,h₁,add_sub_add_comm,mul_add]
    exact (abs_add_le _ _).trans (add_le_add ha.velocity hb.velocity)
  · rw [Strategy.append_meanQ,Nat.cast_add,add_mul,h₂]
    linarith only [ha.price,hb.price]
  rw [Strategy.append_meanE,Nat.cast_add,mul_add]
  exact add_le_add ha.error hb.error

variable {F : Filter ℕ} {C : ℕ → Setup}

theorem rational_mix (hx : x ∈ attainable F C P) (hy : y ∈ attainable F C P)
    {k n : ℕ} (h : k ≤ n) (hn : 0 < n) :
    (k/(n:ℝ)) • x + (1-k/(n:ℝ)) • y ∈ attainable F C P := by
  intro ε he
  obtain ⟨t,r,M,ht,hM,hx⟩ := hx ε he
  obtain ⟨s,d,N,hs,hN,hy⟩ := hy ε he
  have hp : 0 < t*(s*k)+s*(t*(n-k)) := by
    have : t*(s*k)+s*(t*(n-k)) = t*s*n := by
      rw [← mul_assoc,← mul_assoc s t,mul_comm s t,← mul_add,Nat.add_sub_of_le h]
    rw [this]
    positivity
  have hm := inflation_nonneg hM (s*k)
  have hm' := inflation_nonneg hN (t*(n-k))
  refine ⟨_,r*(s*k)+d*(t*(n-k)),4*(inflation M (s*k)+inflation N (t*(n-k))),hp,
    by positivity,?_⟩
  filter_upwards [hx,hy] with i hi hi'
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hi'
  refine ⟨_,(ha.runs (s*k)).append (hb.runs (t*(n-k))) ?_ ?_⟩
  all_goals
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Nat.cast_mul,Nat.cast_sub h]
    field_simp
    ring

theorem convex (F : Filter ℕ) (C : ℕ → Setup) (P : ℕ) : Convex ℝ (attainable F C P) := by
  intro x hx y hy a b ha hb he
  have ht := (tendsto_nat_floor_mul_div_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [show b = 1-a by linarith]
  apply (closed F C P).mem_of_tendsto ((ht.smul_const x).add ((ht.const_sub 1).smul_const y))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₁ : ⌊a*n⌋₊ ≤ n := by
    simpa only [Nat.floor_natCast] using Nat.floor_mono
      (mul_le_of_le_one_left (Nat.cast_nonneg n) (show a ≤ 1 by linarith))
  exact rational_mix hx hy h₁ hn

end
end KPZ.Hull
