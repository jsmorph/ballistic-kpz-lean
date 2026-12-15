module

public import KPZ.RoadUpper.Mesh
public import KPZ.Road.Assemble

@[expose] public section

namespace KPZ.RoadUpper

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad Barrier
open scoped Witness

variable {α r s t p q : ℝ} {i j n h H R : ℕ} {x y z : ℤ} {ω : Sample n} {D : Box}

open Separation hiding duration

variable {σ v δ C : ℝ} {a : PriceScales} {w : ℕ → ℝ} {J k Λ : ℕ}

open Road

variable {u B W : ℝ} {M N m : ℕ}

theorem rounded_displacement (hΛ : 0 < Λ) (hs : Parameters s M) (ha : Admissible M N u)
    (hu : u ≤ v) (hv : 2 ≤ s*(n*v)) (j : ℤ) :
    let f := frame Λ s N u
    let x := ⌊f.slope*j⌋
    let y := ⌊f.slope*((j+↑(n*Λ^10):ℤ):ℝ)⌋
    |((y-x:ℤ):ℝ)| ≤ (1-s/2)*(n*v) := by
  let c := (frame Λ s N u).slope
  have hh : |c * (↑(n*Λ^10):ℝ)| ≤ v*(1-s)*n := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n*Λ^10))]
    apply (piece_speed hΛ hs ha _).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (by linarith [hs.small])) (Nat.cast_nonneg _)
  dsimp only
  rw [Int.cast_add,Int.cast_natCast,Int.cast_sub,abs_le]
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  constructor <;> linarith only [hl,hu,hv,Int.floor_le (c*j),Int.lt_floor_add_one (c*j),
    Int.floor_le (c*((j:ℝ)+(↑(n*Λ^10):ℝ))),Int.lt_floor_add_one (c*((j:ℝ)+(↑(n*Λ^10):ℝ)))]

theorem reach (hΛ : 0 < Λ) (hs : Parameters s M) (ha : Admissible M N u)
    (hu : u ≤ v) (hv : 2 ≤ s*(n*v)) (hv' : v ≤ 1) (hn : n ≤ N)
    (hr : B*W+2+v*n ≤ N*u*s/1000) (h : MeshCharge Λ n B W (s/2) C q v)
    (j : ℤ) : Reach Λ (frame Λ s N u) (C*q) j (n*Λ^10) := by
  obtain ⟨R,hR,hb⟩ := h
  let f := frame Λ s N u
  let x := ⌊f.slope*j⌋
  let y := ⌊f.slope*((j+↑(n*Λ^10):ℤ):ℝ)⌋
  have hj : |((y-x:ℤ):ℝ)| ≤ (1-s/2)*(n*v) := rounded_displacement hΛ hs ha hu hv j
  obtain ⟨hx,hc⟩ := hb (y-x) hj
  have hx' : (y-x).natAbs ≤ n*Λ^10 := by
    apply le_trans _ (Nat.le_mul_of_pos_right n (by positivity))
    apply (Nat.cast_le (α := ℝ)).mp
    rw [cast_abs_int]
    linarith only [hj,hv,mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg n)]
  have hr' : (↑(R+1:ℕ):ℝ)+1+|f.slope| * (↑(n*Λ^10):ℝ) ≤ f.radius := by
    apply le_trans _ hr
    rw [Nat.cast_succ]
    have hp := mul_pos ha.positive hs.positive
    have hv' : |f.slope| * (↑(n*Λ^10):ℝ) ≤ u*(1-s)*n := piece_speed hΛ hs ha n
    linarith only [hv',hR,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n),
      mul_nonneg hp.le (Nat.cast_nonneg n)]
  have fit : BoxFits f j x (n*Λ^10) (R+1) := by
    refine ⟨?_,hr',?_,hr'.trans ?_⟩
    · unfold x
      rw [abs_le]
      constructor <;> linarith [Int.floor_le (f.slope*j),Int.lt_floor_add_one (f.slope*j)]
    · change (↑(n*Λ^10):ℝ) ≤ 10*(N*(Λ:ℝ)^10)
      rw [Nat.cast_mul,Nat.cast_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n ≤ 10*N by omega)) (by positivity)
    · change (N:ℝ)*u*s/1000 ≤ 10*(N*u)
      have he := mul_le_mul_of_nonneg_left hs.small.le
        (mul_nonneg (Nat.cast_nonneg N) ha.positive.le)
      linarith [mul_nonneg (Nat.cast_nonneg N) ha.positive.le]
  have hx'' := Nat.le_succ_of_le hx
  refine ⟨fit.path Λ hx' hx'',fun ω => (fit.path_endpoints Λ hx' hx'' ω).1,fun ω => ?_,?_⟩
  · rw [(fit.path_endpoints Λ hx' hx'' ω).2,add_sub_cancel]
  · rw [fit.path_mean,mul_assoc,mul_comm (Penalty.tau Λ:ℝ),time_layers hΛ]
    exact hc


theorem period_bound {d : ℕ} (hΛ : 0 < Λ) (hs : Parameters s M) (ha : Admissible M N u)
    (hd : 0 < d) (hu : u ≤ v) (hv : 2 ≤ s*(d*v)) (hv' : v ≤ 1) (hn : 2*d ≤ N)
    (hr : B*W+2+v*(2*d) ≤ N*u*s/1000)
    (h : ∀ n : ℕ, d ≤ n → n ≤ 2*d → MeshCharge Λ n B W (s/2) C q v) :
    Road.price Λ s N u ≤ C*q*(N*(1+s)) := by
  obtain ⟨r,hr'⟩ := hs.divisible ha.time
  have he : (frame Λ s N u).layers = (N+r)*Λ^10 := by
    rw [← Nat.cast_inj (R := ℝ),frame_layers Λ hs ha,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,hr']
    ring
  have hh : Reach Λ (frame Λ s N u) (C*q) 0 (frame Λ s N u).layers := by
    rw [he]
    apply Reach.assemble hd _ (by omega)
    intro n h₁ h₂ j
    have h₃ := ha.positive.trans_le hu
    exact reach hΛ hs ha hu
      (hv.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) h₃.le) hs.positive.le))
      hv' (h₂.trans hn)
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast h₂) h₃.le)).trans hr)
      (h n h₁ h₂) j
  exact hh.price hΛ hs ha

end
end KPZ.RoadUpper
