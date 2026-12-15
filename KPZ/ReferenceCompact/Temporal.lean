module

public import KPZ.ReferenceCompact.Point

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}

def advance (a : ℤ) (z : Environment) : Environment := fun t => z (a+t)

theorem advance_law (a : ℤ) : MeasurePreserving (advance a) field field :=
  ⟨by unfold advance; fun_prop,Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℤ => iid (expMeasure 1)) (Equiv.addLeft a).injective⟩

theorem point_shift (h : Window K X m (j-i)) (hu : 1 ≤ u) :
    Except field (24*exp (-u)) (fun z => |Reference.point z i m j| ≤ margin K*u^3*X) := by
  have he := (h.point_bound hu).pull (moveField_law i)
  simpa only [point_move,zero_add,sub_add_cancel] using he

theorem diagonal_window (hK : 1 ≤ K) (hD : 1 ≤ D) (hr : D^3 = 2*r) :
    Window K D (2*r) r := by
  refine ⟨hK,hD,?_,?_,?_,?_⟩
  · push_cast
    rw [hr]
    exact le_mul_of_one_le_left (by positivity) hK
  · push_cast
    rw [hr]
    exact le_mul_of_one_le_left (by positivity) hK
  · push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),sub_self,abs_zero]
    have := zero_lt_one.trans_le hK
    positivity
  push_cast
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),sub_self,abs_zero]
  positivity

theorem Window.temporal (h : Window K X m j) (h' : Window K X (m+2*r) (r+j))
    (hD : 1 ≤ D) (hD' : D ≤ K*X) (hr : D^3 = 2*r) (hu : 1 ≤ u) :
    Except field (38*exp (-u)) (fun z =>
      |Reference.point z 0 (m+2*r) (r+j) - Reference.point z 0 m j| ≤ margin K*u^3*D) := by
  have ha := h.upper h' hD hD' (by push_cast;exact hr.ge)
    (by push_cast;rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),sub_self,abs_zero]
        exact sq_nonneg _) (Or.inr (by omega)) hu
  have hd := point_shift (i := j) (j := r+j) (m := 2*r)
    (by rw [add_sub_cancel_right];exact diagonal_window h.big hD hr) hu
  have he := hd.pull (advance_law m)
  rw [show 38*exp (-u) = 14*exp (-u)+24*exp (-u) by ring]
  apply (ha.and he).imp
  rintro z ⟨hh,hv⟩
  have hl := point_split_lower (s := m) (t := 2*r) z h.feasible.1
    (show j ≤ 0+(m:ℤ) by simpa using h.feasible.2) (show j ≤ r+j by omega) (by omega)
  change |Reference.point (delay m z) j (2*r) (r+j)| ≤ margin K*u^3*D at hv
  exact abs_le.mpr ⟨by linarith only [hl,(abs_le.mp hv).1],hh⟩

end
end KPZ.ReferenceCompact
