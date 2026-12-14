module

public import KPZ.Junction.Allowance
public import KPZ.Comparison.Chains

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Comparison

def diagonal (A B : ℕ) (o z : Point) : Point :=
  (o.1+A*(z.1+z.2),o.2+B*(z.1-z.2))

def bottom (A B T : ℕ) (o : Point) := future T (diagonal A B o (-1,-1))

def top (A B T : ℕ) (o : Point) (n : ℕ) := past T (diagonal A B o ((n:ℤ)+1,(n:ℤ)+1))

variable {A B J P T n : ℕ} {x y : Point} {w : List Point}

theorem diagonal_slow (h : J+2*T+2*B ≤ A) (o : Point)
    (hxy : x.1 ≤ y.1 ∧ x.2 ≤ y.2 ∧ x ≠ y) :
    Slow J (future T (diagonal A B o x)) (past T (diagonal A B o y)) := by
  have hx : x.1 ≠ y.1 ∨ x.2 ≠ y.2 :=
    or_iff_not_imp_left.mpr fun h => fun h' => hxy.2.2 (Prod.ext (not_not.mp h) h')
  let t := y.1+y.2-(x.1+x.2)
  let d := y.1-y.2-(x.1-x.2)
  have ht : 1 ≤ t := by unfold t; omega
  have hd : -t ≤ d ∧ d ≤ t := by unfold t d; omega
  have ha : (J:ℤ)+2*T + 2*B ≤ A := by exact_mod_cast h
  have he : (J:ℤ)+2*T+2*B*t ≤ A*t := by
    have hh := mul_le_mul_of_nonneg_right ha (show 0 ≤ t by omega)
    have hh' := mul_le_mul_of_nonneg_left ht (show (0:ℤ) ≤ J+2*T by positivity)
    linarith
  have hp := mul_le_mul_of_nonneg_left hd.1 (Int.natCast_nonneg B)
  have hq := mul_le_mul_of_nonneg_left hd.2 (Int.natCast_nonneg B)
  have h₁ : (past T (diagonal A B o y)).1 - (future T (diagonal A B o x)).1 = A*t-2*T := by
    simp only [future,past,diagonal,t]
    ring
  have h₂ : (past T (diagonal A B o y)).2 - (future T (diagonal A B o x)).2 = B*d := by
    simp only [future,past,diagonal,d]
    ring
  rw [Slow,h₁,h₂,abs_eq_max_neg]
  have := Int.natCast_nonneg J
  have := mul_nonneg (Int.natCast_nonneg B) (by omega : 0 ≤ t)
  rw [mul_neg] at hp
  rw [mul_assoc] at he
  omega

theorem diagonal_separated (h : J+2*T+2*B ≤ A) (o : Point) (hw : Chain n w) :
    Separated J T (bottom A B T o) (top A B T o n) (w.map (diagonal A B o)) := by
  refine ⟨diagonal_slow h o ?_,?_,?_,?_⟩
  · simp only [ne_eq,Prod.mk.injEq]
    omega
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hx₁,hx₂⟩ := (Finset.mem_Icc.mp (hw.1 _ hx)).1
    apply diagonal_slow h
    have he : 0 ≤ x.1 := hx₁
    have hf : 0 ≤ x.2 := hx₂
    exact ⟨by omega,by omega,fun h => by have := congrArg Prod.fst h; simp only at this; omega⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hx₁,hx₂⟩ := (Finset.mem_Icc.mp (hw.1 _ hx)).2
    apply diagonal_slow h
    have he : x.1 ≤ n := hx₁
    have hf : x.2 ≤ n := hx₂
    exact ⟨by omega,by omega,fun h => by have := congrArg Prod.fst h; simp only at this; omega⟩
  · rw [List.pairwise_map]
    exact hw.2.imp (fun hxy => diagonal_slow h o hxy)

theorem diagonal_span (A B T : ℕ) (o : Point) (n : ℕ) :
    ((↑((top A B T o n).1-(bottom A B T o).1).toNat:ℝ)+1) ≤
      (4*A+1)*((n:ℝ)+1) := by
  have he : (top A B T o n).1-(bottom A B T o).1 = (A:ℤ)*(2*n+4)-2*T := by
    simp only [top,bottom,future,past,diagonal]
    ring
  rw [he]
  have ha : ((A:ℤ)*(2*n+4)-2*T).toNat ≤ A*(2*n+4) := by
    rw [Int.toNat_le]
    push_cast
    omega
  have hb : (↑((A:ℤ)*(2*n+4)-2*T).toNat:ℝ) ≤ A*(2*n+4) := by exact_mod_cast ha
  linarith [Nat.cast_nonneg (α := ℝ) n,mul_nonneg (Nat.cast_nonneg (α := ℝ) A)
    (Nat.cast_nonneg (α := ℝ) n)]

namespace Setup

variable (c : Setup)

theorem upRight_saving (hs : Spacing J P) (ht : 0 < T) (h : J+2*T+2*B ≤ A)
    (o : Point) (n : ℕ) :
    (∫ ω, upRight n (fun x => c.saving P T (diagonal A B o x) ω) ∂inputs c.Λ) ≤
      chainBound P * (4*A+1) * ((n:ℝ)+1) := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (diagonal_span A B T o n) (chainBound_pos P).le)
  apply c.adaptive_saving hs ht
  · exact integrable_upRight (Z := fun x => c.saving P T (diagonal A B o x))
      (fun _ => c.saving_measurable _ _ _) (fun _ => c.saving_integrable _ _ _) n
  exact ae_of_all _ fun ω => by
    obtain ⟨w,hw,he⟩ := upRight_max n (fun x => c.saving P T (diagonal A B o x) ω)
    exact ⟨_,diagonal_separated h o hw,by rw [he,collected,List.map_map]; exact le_rfl⟩

end Setup

end
end KPZ.Junction
