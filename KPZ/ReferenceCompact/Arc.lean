module

public import KPZ.ReferenceCompact.Temporal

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
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}

def span (a b : ℤ) : ℕ := 2*(b-a).toNat

/-- At even layer 2a the centered site i corresponds to lattice site i+a. -/
def arc (a b i j : ℤ) (z : Environment) :=
  Reference.point (advance (2*a) z) (i+a) (span a b) (j+b)

def entry (a i : ℤ) (z : Environment) := z (2*a-1) (i+a)

theorem entry_law (a i : ℤ) : MeasurePreserving (entry a i) field (expMeasure 1) :=
  (measurePreserving_eval_infinitePi (fun _ : ℤ => expMeasure 1) (i+a)).comp
    (measurePreserving_eval_infinitePi (fun _ : ℤ => iid (expMeasure 1)) (2*a-1))

theorem entry_bound (a i : ℤ) (u : ℝ) :
    Except field (2*exp (-u)) (fun z => |entry a i z| ≤ 2*u) := by
  have hh : Except (expMeasure 1) (2*exp (-u)) (fun x => x ≤ 2*u) := by
    have he := weight_exp zero_lt_one (show (0:ℝ) < 1/2 by norm_num)
    rw [show 1-1/2 = (1:ℝ)/2 by norm_num,show 1/(1/2) = 2*exp 0 by norm_num] at he
    rw [← zero_sub u]
    apply exp_test (X := id) measurable_id he.le (by norm_num)
    intro x hx
    dsimp
    linarith only [lt_of_not_ge hx]
  apply (hh.pull (entry_law a i)).eventually
  filter_upwards [nonnegative] with z hz he
  rwa [abs_of_nonneg (show 0 ≤ entry a i z from hz _ _)]

def translate (a i : ℤ) (z : Environment) := moveField (i+a) (advance (2*a) z)

theorem translate_law (a i : ℤ) : MeasurePreserving (translate a i) field field :=
  (moveField_law _).comp (advance_law _)

theorem span_cast (h : a₀ ≤ b₀) : (span a₀ b₀ : ℤ) = 2*(b₀-a₀) := by
  unfold span
  omega

theorem span_add (ha : a₀ ≤ a₁) (hb : a₁ ≤ b₀) :
    span a₀ b₀ = span a₀ a₁ + span a₁ b₀ := by unfold span;omega

theorem arc_eq (a b i j : ℤ) (z : Environment) :
    arc a b i j z = Reference.point (translate a i z) 0 (span a b) (j-i+(b-a)) := by
  rw [translate,point_move,zero_add,show j-i+(b-a)+(i+a) = j+b by ring]
  rfl

theorem arc_shift (a b i j d k : ℤ) (z : Environment) :
    arc a b i j (translate d k z) = arc (a+d) (b+d) (i+k) (j+k) z := by
  have he : advance (2*a) (translate d k z) =
      moveField (k+d) (advance (2*(a+d)) z) := by
    funext s
    simp only [translate,advance,moveField]
    rw [show 2*d+(2*a+s) = 2*(a+d)+s by ring]
  rw [arc,he,point_move,arc,show i+a+(k+d)=i+k+(a+d) by ring,
    show j+b+(k+d)=j+k+(b+d) by ring]
  simp [span]

@[fun_prop] theorem continuous_arc (a b i j : ℤ) : Continuous (arc a b i j) :=
  (continuous_point _ _ _).comp (show Continuous (advance (2*a)) by unfold advance;fun_prop)

def Valid (K X : ℝ) (a b i j : ℤ) : Prop :=
  Window K X (span a b) (j-i+(b-a))

theorem Valid.feasible (h : Valid K X a₀ b₀ i j) :
    a₀ < b₀ ∧ i+a₀ ≤ j+b₀ ∧ j+b₀ ≤ i+a₀+span a₀ b₀ := by
  have hp := Window.positive h
  obtain ⟨hl,hu⟩ := Window.feasible h
  unfold span at *
  omega

theorem Valid.bound (h : Valid K X a₀ b₀ i j) (hu : 1 ≤ u) :
    Except field (24*exp (-u)) (fun z => |arc a₀ b₀ i j z| ≤ margin K*u^3*X) := by
  simp_rw [arc_eq]
  exact (Window.point_bound h hu).pull (translate_law _ _)

theorem Valid.right (h : Valid K X a₀ b₀ i j) (h' : Valid K X a₀ b₀ i k)
    (hD : 1 ≤ D) (hD' : D ≤ K*X) (hk : |(k:ℝ)-j| ≤ D^2) (hu : 1 ≤ u) :
    Except field (28*exp (-u)) (fun z =>
      |arc a₀ b₀ i j z - arc a₀ b₀ i k z| ≤ margin K*u^3*D) := by
  simp_rw [arc_eq]
  refine (Window.spatial h h' hD hD' ?_ hu).pull (translate_law a₀ i)
  push_cast
  convert hk using 2
  ring

theorem Valid.later (h : Valid K X a₀ b₀ i j) (h' : Valid K X a₀ b₁ i j)
    (hb : b₀ ≤ b₁) (hD : 1 ≤ D) (hD' : D ≤ K*X)
    (hr : D^3 = 2*((b₁:ℝ)-b₀)) (hu : 1 ≤ u) :
    Except field (38*exp (-u)) (fun z =>
      |arc a₀ b₁ i j z - arc a₀ b₀ i j z| ≤ margin K*u^3*D) := by
  have he : j-i+(b₁-a₀) = (↑(b₁-b₀).toNat:ℤ)+(j-i+(b₀-a₀)) := by omega
  simp_rw [arc_eq,span_add h.feasible.1.le hb,he]
  refine (Window.temporal (r := (b₁-b₀).toNat) h ?_ hD hD' ?_ hu).pull (translate_law a₀ i)
  · unfold Valid at h'
    rw [he,span_add h.feasible.1.le hb] at h'
    exact h'
  rw [hr]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hb)).symm

end
end KPZ.ReferenceCompact
