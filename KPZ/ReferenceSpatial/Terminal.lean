module

public import KPZ.ReferenceSpatial.Walk
public import KPZ.ReferenceSpatial.Shift
public import KPZ.Reference.Mixture
public import KPZ.Comparison.Endpoint.Events

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
open Response (walk)
variable {β : Rate}
open Comparison.Endpoint

def reverse (m : ℕ) := Prod.map (id : Row → Row) (backEnv m)

theorem reverse_law (m : ℕ) (β : Rate) :
    MeasurePreserving (reverse m) (process β) (process β) :=
  (MeasurePreserving.id _).prod (backEnv_law _)

def offset (m : ℕ) (i : ℤ) := -i-↑(m/2:ℕ)

theorem offset_floor (m : ℕ) : |2*((↑(m/2:ℕ):ℤ):ℝ)-(m:ℝ)| ≤ 1 := by
  exact_mod_cast (show |2*(↑(m/2:ℕ):ℤ)-(m:ℤ)| ≤ 1 by rw [abs_le];omega)

theorem Towards.back_good (h : Towards β D (offset m i)) (hD : 2 ≤ D)
    (hm : (m:ℝ) ≤ D^3) (hi : (R+8)*D^2 ≤ |(offset m i:ℝ)|) :
    1/2 ≤ (process β).real {w | (R-800)*D ≤ backValue m w i} := by
  let j := offset m i
  have h₁ : Except (iid (stepLaw β)) (1/4) (fun x => R*D ≤ walk j x) := by
    simpa only [Comparison.Endpoint.Except,not_le] using h.walk_lower hD hi
  have h₂ : Except (process β) (1/4)
      (fun w => -(800*D) ≤ Reference.height m w (↑(m/2:ℕ))) := by
    simpa only [Comparison.Endpoint.Except,not_le] using
      diagonal_lower hD hm (offset_floor m) (h.bound hD)
  have h₃ := h₁.pull (measurePreserving_fst (ν := field))
  have h₄ := h₂.pull ((moveState_law β j).comp (reverse_law m β))
  have he : Except (process β) (1/4 + 1/4) (fun w => (R-800)*D ≤ backValue m w i) := by
    apply (h₃.and h₄).imp
    intro w hw
    have hv : -(800*D) ≤ Reference.height m (moveState j (reverse m w)) (↑(m/2:ℕ)) := hw.2
    rw [height_move,show (↑(m/2:ℕ):ℤ)+j = -i by unfold j offset;omega] at hv
    rw [back_identity]
    apply le_max_of_le_right
    change -(800*D) ≤ Reference.height m (w.1,backEnv m w.2) (-i) - walk j w.1 at hv
    linarith only [hv,hw.1]
  have hs : MeasurableSet {w | (R-800)*D ≤ backValue m w i} :=
    measurableSet_le measurable_const (measurable_back m i)
  have h₅ : (process β).real {w | (R-800)*D ≤ backValue m w i}ᶜ ≤ 1/4+1/4 := he
  rw [probReal_compl_eq_one_sub hs] at h₅
  linarith

theorem back_upper (hD : 2 ≤ D) (hm : (2*m+1:ℝ) ≤ D^3)
    (hb : |2*β.val-1| ≤ 1/(2*D)) (u : ℝ) :
    (process β).real {w | (4*u+10)*D ≤ backValue (2*m) w (-m)} ≤ 2*exp (-u) := by
  have h₁ := diagonal_upper hD (l := 2*m+1) (i := m)
    (by push_cast;exact hm) (by push_cast;rw [abs_le];constructor <;> linarith) hb (4*u+8)
  have h₂ : Except (process β) (2*exp (-u))
      (fun w => Reference.height (2*m+1) w m < (4*u+8)*D) := by
    rw [show -(u:ℝ) = 2-(4*u+8)/4 by ring]
    simpa only [Comparison.Endpoint.Except,not_lt] using h₁
  have h₃ : MeasurePreserving (fun w : State => w.2 (-1) (-m)) (process β) (expMeasure 1) :=
    (measurePreserving_eval_infinitePi (fun _ : ℤ => expMeasure 1) _).comp
      ((measurePreserving_eval_infinitePi (fun _ : ℤ => iid (expMeasure 1)) _).comp
        measurePreserving_snd)
  have hv : Except (process β) (2*exp (-u)) (fun w => backValue (2*m) w (-m) < (4*u+10)*D) := by
    apply (h₂.pull (reverse_law _ _)).eventually
    filter_upwards [h₃.quasiMeasurePreserving.ae Reference.ae_nonneg] with w hw hg
    change Reference.height (2*m+1) (w.1,backEnv (2*m) w.2) m < (4*u+8)*D at hg
    rw [backValue,neg_neg]
    linarith only [hw,hg,hD]
  simpa only [Comparison.Endpoint.Except,not_lt] using hv

end
end KPZ.ReferenceSpatial
