module

public import KPZ.Delay.First
public import KPZ.Delay.Transport

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {d x y j : ℤ} {k l m : ℕ} {p q r : History} {i : Bool} {b : ℝ} {M : ℕ}

def Favor (d : ℤ) (i : Bool) (r : History) (b : ℝ) : Prop :=
  best r (source d i) + price b i < best r (source d (!i)) + price b (!i) ∧
  best r (source d (!i)) + price b (!i) ≤ best r (source d i) + price b i + 1/2

theorem Favor.top (h : Favor d i r b) :
    maximum d b r = best r (source d (!i)) + price b (!i) := by
  cases i <;> simp [maximum,source,price,Favor] at h ⊢ <;> linarith

theorem Favor.leads (h : Favor d i r b) (hr : Leg r (source d (!i)) x (best r (source d (!i)))) :
    Leads d b r (!i) x (best r (source d (!i))) := by
  refine ⟨hr,fun n hn => ?_⟩
  rw [Bool.not_not] at hn ⊢
  exact lt_of_le_of_lt (add_le_add_left (Nat.cast_le.mpr (leg_bound hn)) _) h.1

theorem Favor.ordinary (h : Favor d i r b) : ordinary b := by
  intro z e
  subst b
  cases i <;> simp [source,price,Favor] at h
  · have h₁ : (best r 0 : ℤ) < best r d + z := by exact_mod_cast h.1
    have h₂ : (best r d:ℤ)+z < best r 0+1 := by exact_mod_cast (show (best r d:ℝ)+z < best r 0+1 by linarith)
    omega
  · have h₁ : (best r d:ℤ)+z < best r 0 := by exact_mod_cast h.1
    have h₂ : (best r 0:ℤ) < (best r d:ℤ)+z+1 := by
      exact_mod_cast (show (best r 0:ℝ) < best r d+z+1 by linarith)
    omega

theorem First.prices (h : First d i j p q k l) (hb : Favor d i (p ++ j::q) b) :
    k + price b i < l + price b (!i) ∧ l + price b (!i) ≤ k + price b i + 1/2 := by
  unfold Favor at hb
  rw [h.ej,h.ew] at hb
  push_cast at hb
  constructor <;> linarith

theorem First.jump_leads (h : First d i j p q k l) (hb : Favor d i (p ++ j::q) b) :
    Leads d b p i j k := by
  refine ⟨h.jump,fun n hn => ?_⟩
  have hs : (n:ℝ)+1 ≤ l := by
    exact_mod_cast (show n+1 ≤ l from by_contra fun e => h.strictJump (leg_reduce hn (by omega)))
  linarith [(h.prices hb).2]

theorem First.wait_leads (h : First d i j p q k l) (hb : Favor d i (p ++ j::q) b) :
    Leads d b p (!i) (neighbor i j) l := by
  refine ⟨h.wait,fun n hn => ?_⟩
  rw [Bool.not_not] at hn ⊢
  have hs : (n:ℝ) ≤ k := Nat.cast_le.mpr (by_contra fun e => h.strictWait (leg_reduce hn (by omega)))
  linarith [(h.prices hb).1]

def vacant (i : Bool) (j : ℤ) : ℤ := if i then j-1 else j

theorem vacant_step (i : Bool) (j : ℤ) :
    Leg [shift i j] (shift i j) (vacant i j) 0 ∧
      Leg [vacant i j,vacant i j] (vacant i j) (shift (!i) (neighbor i j)) 1 := by
  constructor
  · apply (Reversal.step_iff _ _ _).mpr
    cases i <;> simp [shift,vacant]
  have h₁ : Leg [vacant i j] (vacant i j) (vacant i j) 1 :=
    (Reversal.step_iff _ _ _).mpr (by omega)
  have h₂ : Leg [vacant i j] (vacant i j) (shift (!i) (neighbor i j)) 0 := by
    apply (Reversal.step_iff _ _ _).mpr
    cases i <;> simp [shift,vacant,neighbor]
  exact h₁.append h₂

theorem First.fixed (h : First d i j p q k l) (hb : Favor d i (p ++ j::q) b)
    (hd : 0 < d) (hj : j ∈ window 0 M) (hy : neighbor i j ∈ window 0 M)
    (h₁ : j ∉ r) (h₂ : neighbor i j ∉ r) :
    cut M d b (p ++ j::r) = vacant i j := by
  obtain ⟨u,hu⟩ := (h.jump_leads hb).keep_many hd (q := j::r)
    (by simp only [List.mem_cons,not_or]; exact ⟨by have := neighbor_step i j; omega,h₂⟩)
  have hv' : ∃ v, Leads d b (p ++ j::r) (!i) (neighbor i j) v := by
    have hkeep : ∃ v, Leads d b (p ++ [j]) (!i) (neighbor i j) v := by
      obtain ⟨z,hz⟩ := leg_best q (neighbor i j)
      have hn := h.wait.append (Leg.wait [j] _)
      have hp : Leg (p ++ j::q) (source d (!i)) z (best (p ++ j::q) (source d (!i))) := by
        rw [h.ew]
        simpa using hn.append hz
      have hl := hb.leads hp
      rw [show p ++ j::q = (p ++ [j]) ++ q by simp] at hl
      exact ⟨l+0,hl.before hn hz (by simp [h.ew])⟩
    obtain ⟨v,hv⟩ := hkeep
    simpa using hv.keep_many hd (q := r) (by simpa)
  obtain ⟨v,hv⟩ := hv'
  cases i
  · have hu' := hu.left hj
    have hv' := hv.right hd hy
    simp only [vacant,neighbor,Bool.false_eq_true,↓reduceIte] at *
    omega
  · have hu' := hu.right hd hj
    have hv' := hv.left hy
    simp only [vacant,neighbor,↓reduceIte] at *
    omega

end
end KPZ.Delay
