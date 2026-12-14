module

public import KPZ.Penalty.Centered

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Vertex

def Vertex.shift (a : Vertex) (p : Point) : Vertex :=
  match a with
  | .site j x => .site (j+p.1) (x+p.2)
  | .mid j x => .mid (j+p.1) (x+p.2)

def Vertex.flip : Vertex → Vertex
  | .site j x => .site j (-x)
  | .mid j x => .mid j (-x-1)

def arrival (Λ : ℕ) (a : Point) (z : Environment) :=
  potential Λ a z + cost Λ a .right z - v Λ * (tau Λ:ℝ) / 2

def correction (Λ : ℕ) : Vertex → Environment → ℝ
  | .site j x => potential Λ (j,x)
  | .mid j x => fun z => min (arrival Λ (j,x) z) (arrival Λ (j,x+1) z)

variable {Λ : ℕ}

@[fun_prop] theorem measurable_arrival (Λ : ℕ) (a : Point) : Measurable (arrival Λ a) :=
  ((measurable_potential _ _).add (measurable_cost _ _ _)).sub_const _

theorem integrable_arrival (Λ : ℕ) (a : Point) : Integrable (arrival Λ a) (world Λ) :=
  ((integrable_potential _ _).add (integrable_cost _ _ _)).sub (integrable_const _)

@[fun_prop] theorem measurable_correction (Λ : ℕ) (a : Vertex) : Measurable (correction Λ a) := by
  cases a with
  | site => exact measurable_potential _ _
  | mid => exact (measurable_arrival _ _).min (measurable_arrival _ _)

theorem integrable_correction (Λ : ℕ) (a : Vertex) : Integrable (correction Λ a) (world Λ) := by
  cases a with
  | site => exact integrable_potential _ _
  | mid => exact (integrable_arrival _ _).inf (integrable_arrival _ _)

theorem integral_correction (hΛ : 0 < Λ) (j x : ℤ) :
    (∫ z, correction Λ (.site j x) z ∂world Λ) = 0 :=
  integral_potential hΛ (j,x)

theorem arrival_translate (Λ : ℕ) (a b : Point) :
    (fun z => arrival Λ a (translate b z)) =ᵐ[world Λ]
      fun z => arrival Λ (a+b) z - potential Λ b z := by
  filter_upwards [potential_translate Λ a b] with z hz
  have hc : cost Λ a .right (translate b z) = cost Λ (a+b) .right z := rfl
  rw [arrival,arrival,hz,hc]
  ring

theorem arrival_reflect (Λ : ℕ) (a : Point) :
    (fun z => arrival Λ a (reflect z)) =ᵐ[world Λ] arrival Λ (mirror a) := by
  filter_upwards [potential_reflect Λ a] with z hz
  rw [arrival,arrival,hz]
  rfl

theorem correction_translate (Λ : ℕ) (a : Vertex) (b : Point) :
    (fun z => correction Λ a (translate b z)) =ᵐ[world Λ]
      fun z => correction Λ (a.shift b) z - potential Λ b z := by
  cases a with
  | site j x => exact potential_translate Λ (j,x) b
  | mid j x =>
    filter_upwards [arrival_translate Λ (j,x) b,arrival_translate Λ (j,x+1) b] with z h h'
    have he : ((j,x+1):Point)+b = (j+b.1,x+b.2+1) := by ext <;> simp [add_right_comm x 1]
    simp only [correction,Vertex.shift,h,h',he,min_sub_sub_right]
    rfl

theorem correction_reflect (Λ : ℕ) (a : Vertex) :
    (fun z => correction Λ a (reflect z)) =ᵐ[world Λ] correction Λ a.flip := by
  cases a with
  | site j x => exact potential_reflect Λ (j,x)
  | mid j x =>
    filter_upwards [arrival_reflect Λ (j,x),arrival_reflect Λ (j,x+1)] with z h h'
    simp only [correction,Vertex.flip,h,h',mirror,show -(x+1) = -x-1 by omega,sub_add_cancel]
    rw [min_comm]

theorem correction_covariant (Λ : ℕ) :
    ∀ᵐ z ∂world Λ, ∀ a b : Vertex, ∀ p : Point,
      correction Λ b (translate p z) - correction Λ a (translate p z) =
        correction Λ (b.shift p) z - correction Λ (a.shift p) z :=
  ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun p => by
    filter_upwards [correction_translate Λ a p,correction_translate Λ b p] with z ha hb
    rw [ha,hb,sub_sub_sub_cancel_right]

end
end KPZ.Penalty
