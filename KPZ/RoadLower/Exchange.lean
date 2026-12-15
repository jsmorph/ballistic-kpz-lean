module

public import KPZ.RoadLower.ArchSizes
public import KPZ.Road.Sort

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Penalty Road Barrier

variable {h l : ℤ} {Z : Environment} {X : ℤ → ℤ} {B : Block n}

variable {θ C : ℝ} {d e l₀ : ℤ}
open scoped Classical

open ProbabilityTheory
variable {ω η : Inputs}

variable {S U : Finset Point} {A B' : Set Inputs}

variable {Y : ℤ → ℤ}


variable {K L M : ℝ}

variable {J t₀ : ℕ} {ρ A W E : ℝ}

variable {Z' : Environment}

def Dual (Λ : ℕ) (Z : Environment) :=
  ∀ a d, potential Λ (advance a d) Z - potential Λ a Z ≤ Penalty.cost Λ a d Z

def Walk (X : ℤ → ℤ) (h : ℤ) (n : ℕ) :=
  ∀ i, h ≤ i → i < h+n → |X (i+1)-X i| ≤ 1

theorem Paid.walk (hp : Paid D Z X h n) : Walk X h n :=
  fun i hi hj => (hp i hi hj).2.1

theorem Walk.part (hX : Walk X h n) (hl : h ≤ l) (hl' : l+m ≤ h+n) : Walk X l m :=
  fun i hi hj => hX i (hl.trans hi) (hj.trans_le hl')

theorem Walk.dual (hX : Walk X h n) (hz : Dual Λ Z) :
    potential Λ (h+n,X (h+n)) Z - potential Λ (h,X h) Z ≤ travel Λ Z X h n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [travel_succ,Nat.cast_succ,← add_assoc]
    linarith only [travel_step (j := h+n) hz (hX (h+n) (by omega) (by omega)),
      ih (hX.part le_rfl (by omega))]

theorem switch {x' y' : ℤ} (hz : Dual Λ Z) (hx : |x'-x| ≤ 1) (hy : |y'-y| ≤ 1)
    (hs : y < x) (he : x' ≤ y') (h : ℤ) :
    potential Λ (h+1,y') Z - potential Λ (h,x) Z ≤ stepCost Λ Z h x x' := by
  rcases he.eq_or_lt with rfl|he
  · exact travel_step hz hx
  rw [abs_le] at hx hy
  rw [show y'=x by omega]
  exact (travel_step hz (by simp)).trans (stepCost_min _ _ _ _ _)

theorem exchange (hz : Dual Λ Z) (hX : Walk X h n) (hY : Walk Y h n)
    (hs : Y h < X h) (he : X (h+n) ≤ Y (h+n)) :
    ∃ k ≤ n, potential Λ (h+n,Y (h+n)) Z - potential Λ (h,X h) Z ≤
      segment Λ Z X h 0 k + segment Λ Z Y h k n := by
  have hc : ∃ j : ℕ, j < n ∧ Y (h+j) < X (h+j) ∧ X (h+j+1) ≤ Y (h+j+1) := by
    by_contra! hh
    have ht (i : ℕ) (hi : i ≤ n) : Y (h+i) < X (h+i) := by
      induction i with
      | zero => simpa using hs
      | succ i ih =>
        rw [Nat.cast_succ,← add_assoc]
        exact hh i hi (ih (by omega))
    exact he.not_gt (ht n le_rfl)
  obtain ⟨j,hj,h₁,h₂⟩ := hc
  have ha := (hX.part (l := h) (m := j) le_rfl (by omega)).dual hz
  have hb := switch hz (hX (h+j) (by omega) (by omega)) (hY (h+j) (by omega) (by omega))
    h₁ h₂ (h+j)
  have hd := (hY.part (l := h+↑(j+1:ℕ)) (m := n-(j+1)) (by omega) (by omega)).dual hz
  rw [show h+↑(j+1:ℕ)+↑(n-(j+1):ℕ)=h+n by omega] at hd
  refine ⟨j+1,hj,?_⟩
  simp only [segment,Nat.cast_zero,add_zero,Nat.sub_zero,travel_succ,Nat.cast_succ,
    ← add_assoc] at hd ⊢
  linarith only [ha,hb,hd]

theorem segment_mono (he : Z ≤ Z') (Λ : ℕ) (X : ℤ → ℤ) (h : ℤ) (i j : ℕ) :
    segment Λ Z' X h i j ≤ segment Λ Z X h i j :=
  travel_mono (fun t _ _ => he t (X t)) _

theorem Moderate.parts (hm : Moderate Λ W A Z X h (m+r+m)) (he : Z ≤ Z')
    (hi : i ≤ m) (hj : j ≤ m) :
    segment Λ Z' X h 0 i + segment Λ Z' X (h+m+r) j m ≤ travel Λ Z X h (m+r+m)+A := by
  have ha := segment_join Λ Z X h (show i ≤ m+r+m by omega)
  rw [segment_add _ _ _ _ (show i ≤ m+r+j by omega) (by omega)] at ha
  have hb := hm.2 i (m+r+j) (by omega) (by omega)
  have hc : segment Λ Z X h (m+r+j) (m+r+m) = segment Λ Z X (h+m+r) j m := by
    rw [segment_shift _ _ _ _ (Nat.le_add_right (m+r) j) (by omega)]
    simp only [Nat.add_sub_cancel_left,Nat.cast_add,← add_assoc]
  rw [hc] at ha
  linarith only [ha,hb,segment_mono he Λ X h 0 i,segment_mono he Λ X (h+m+r) j m]

theorem arch_exchange (hz : Dual Λ η.1) (he : Z ≤ η.1)
    (hX : Walk X h n) (hm : Moderate Λ b A Z X h n)
    (ht : |(X h:ℝ)-z|+b < W) (hω : η ∈ Arch Λ D h n z W E) :
    potential Λ (h+n,X (h+n)) η.1 - potential Λ (h,X h) η.1 ≤
      travel Λ Z X h n + A - E := by
  obtain ⟨m,r,x,y,B,C,F,rfl,hx,hy,hε,h₁,h₂,h₃⟩ := hω
  obtain ⟨P,hP,hp₀,hp₁,_,hp⟩ := h₁
  obtain ⟨Q,hQ,hq₀,hq₁,hq,_⟩ := h₂
  obtain ⟨U,hU,hu₀,hu₁,_,hu⟩ := h₃
  have hh (i : ℤ) (hi : h ≤ i) (hi' : i ≤ h+↑(m+r+m:ℕ)) : x < X i ∧ X i < y := by
    have hv := hm.1 (i-h).toNat (by omega)
    rw [show h+↑(i-h).toNat=i by omega] at hv
    have ht' : |(X i:ℝ)-z| < W := by
      linarith only [abs_sub_le (X i:ℝ) (X h) z,hv,ht]
    constructor <;> apply (Int.cast_lt (R := ℝ)).mp <;> linarith only [abs_lt.mp ht',hx,hy]
  obtain ⟨i,hi,h₄⟩ := exchange hz (hX.part le_rfl (m := m) (by omega)) hP.walk
    (by rw [hp₀]; exact (hh _ le_rfl (by omega)).1)
    (by rw [hp₁]; exact (hh _ (by omega) (by omega)).2.le)
  obtain ⟨j,hj,h₅⟩ := exchange hz hU.walk (hX.part (by omega) (by omega))
    (by rw [hu₀]; exact (hh _ (by omega) (by omega)).2)
    (by rw [hu₁]; exact (hh _ (by omega) (by omega)).1.le)
  have h₆ := hQ.walk.dual hz
  rw [hp₁] at h₄
  rw [hu₀] at h₅
  rw [hq₀,hq₁] at h₆
  rw [show h+↑(m+r+m:ℕ)=h+m+r+m by omega]
  linarith only [hm.parts he hi hj,h₄,h₅,h₆,hq,hp i m hi le_rfl,hu 0 j (Nat.zero_le j) hj,hε]

end
end KPZ.RoadLower
