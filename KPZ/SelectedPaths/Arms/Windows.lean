module

public import KPZ.SelectedPaths.Arms.Local
public import KPZ.SelectedPaths.Arms.Debt

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower Sharp

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω η : Inputs} {g : Grid}
  {i j k t : ℤ} {u v w : Vertex} {q A B h ζ δ ε : ℝ}
  {d e : Wall g} {p : List Vertex}
  {a b : End g}
  {H L h₀ : ℕ} {x : Point}

def marker (g : Grid) (J h : ℕ) (i k : ℤ) :=
  ∃ t : ℤ, (t:ℝ)*h-2 ≤ levelTime g i k ∧ levelTime g i k ≤ (t:ℝ)*h+2*J+2

def boundary (g : Grid) (J h : ℕ) (i k : ℤ) :=
  marker g J h i k ∨ marker g J h (i+1) k

open Classical in
def windows (g : Grid) (J h H : ℕ) (x : Point) :=
  (columns g H x).filter fun i => boundary g J h i x.2

def span (m : ℕ) (x : Point) : Finset ℤ :=
  Finset.Icc (x.1*(m+1:ℤ)-1) ((x.1+1)*(m+1:ℤ)+1)

def junctions (g : Grid) (J h : ℕ) (k t : ℤ) :=
  let b := ⌊(t*(h:ℝ)-k*g.σ)/(1-g.s)⌋
  Finset.Icc (b-8) (b+4*J+8)

theorem boundary_time (hh : 4*J+100 ≤ h₀) (hH : H = (m+1)*h₀)
    (hi : i ∈ windows g J h₀ H x) :
    ∃ t ∈ span m x, t*(h₀:ℝ)-4 ≤ levelTime g i x.2 ∧
      levelTime g i x.2 ≤ t*(h₀:ℝ)+2*J+4 := by
  classical
  obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
  obtain ⟨hl,hr⟩ := columns_time hi
  have hl' : 4*(J:ℝ)+100 ≤ h₀ := by exact_mod_cast hh
  have hp : 0 < (h₀:ℝ) := by exact_mod_cast (show 0 < h₀ by omega)
  obtain ⟨t,ht,ht'⟩ : ∃ t : ℤ, t*(h₀:ℝ)-4 ≤ levelTime g i x.2 ∧
      levelTime g i x.2 ≤ t*(h₀:ℝ)+2*J+4 := by
    rcases hb with ⟨t,ha,hb⟩|⟨t,ha,hb⟩
    · exact ⟨t,by linarith only [ha],by linarith only [hb]⟩
    simp only [levelTime,Int.cast_add,Int.cast_one] at ha hb ⊢
    exact ⟨t,by linarith only [ha,g.s_pos],by linarith only [hb,g.s_le]⟩
  refine ⟨t,?_,ht,ht'⟩
  rw [span,Finset.mem_Icc]
  rw [hH] at hl hr
  push_cast at hl hr
  constructor <;> rw [← Int.cast_le (R := ℝ)] <;> push_cast <;>
    apply le_of_mul_le_mul_right _ hp <;>
    linarith only [hl,hr,ht,ht',hl',Nat.cast_nonneg (α := ℝ) J]

theorem windows_cover (hh : 4*J+100 ≤ h₀) (hH : H = (m+1)*h₀) (g : Grid) (x : Point) :
    windows g J h₀ H x ⊆ (span m x).biUnion (junctions g J h₀ x.2) := by
  intro i hi
  obtain ⟨t,ht,ha,hb⟩ := boundary_time hh hH hi
  refine Finset.mem_biUnion.mpr ⟨t,ht,?_⟩
  let a := (t*(h₀:ℝ)-x.2*g.σ)/(1-g.s)
  have h₁ := (le_div_iff₀ g.remaining).mp (Int.floor_le a)
  have h₂ := (div_lt_iff₀ g.remaining).mp (Int.lt_floor_add_one a)
  unfold levelTime at ha hb
  change i ∈ Finset.Icc (⌊a⌋-8) (⌊a⌋+4*(J:ℤ)+8)
  rw [Finset.mem_Icc]
  constructor <;> rw [← Int.cast_le (R := ℝ)] <;> push_cast <;>
    apply le_of_mul_le_mul_right _ g.remaining <;>
    linarith only [ha,hb,h₁,h₂,mul_le_mul_of_nonneg_right g.s_le (Nat.cast_nonneg J),
      Nat.cast_nonneg (α := ℝ) J,g.s_le]

theorem windows_card (hh : 4*J+100 ≤ h₀) (hH : H = (m+1)*h₀) (g : Grid) (x : Point) :
    ((windows g J h₀ H x).card:ℝ) ≤ ((m:ℝ)+1)*(4*(4*J+17)) := by
  have hspan : (span m x).card = m+4 := by
    rw [span,Int.card_Icc,add_mul,one_mul]
    omega
  have hsize (t : ℤ) : (junctions g J h₀ x.2 t).card ≤ 4*J+17 := by
    unfold junctions
    dsimp only
    rw [Int.card_Icc]
    omega
  have hu := (Finset.card_le_card (windows_cover hh hH g x)).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ _ (fun t _ => hsize t)))
  rw [hspan,smul_eq_mul] at hu
  exact_mod_cast hu.trans (show (m+4)*(4*J+17) ≤ (m+1)*(4*(4*J+17)) by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega))

def Room (J h : ℕ) (ζ : ℝ) : Prop :=
  4*J+100 ≤ h ∧ 4*(4*(J:ℝ)+17)*(4*ζ+208000000) ≤ 2*ζ*h

theorem room (J : ℕ) (hz : 0 < ζ) : ∃ h, Room J h ζ := by
  obtain ⟨h,ha,hb⟩ := ((eventually_ge_atTop (4*J+100)).and
    (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (4*(4*(J:ℝ)+17)*(4*ζ+208000000)/(2*ζ))))).exists
  exact ⟨h,ha,(div_le_iff₀' (by positivity)).mp hb⟩

end
end KPZ.SelectedPaths.Arms
