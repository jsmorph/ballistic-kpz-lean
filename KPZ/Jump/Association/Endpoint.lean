module

public import KPZ.Jump.Association.Scalar

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

namespace Association

variable {s₀ : Finset ℝ}

structure Endpoint (x y l r z : ℝ) (s : Finset ℝ) : Prop where
  pivot : x ∈ Icc l r
  inside : ∀ w ∈ s, w ∈ Icc l r
  anchor : z ∈ insert x s
  side : (z = l ∧ y < l) ∨ (z = r ∧ r < y)

theorem endpoint (hs : ∃ w ∈ s₀, w ≠ x) :
    ∃ y ∈ s₀, ∃ l r z : ℝ, Endpoint x y l r z (s₀.erase y) := by
  obtain ⟨w,hw,hn⟩ := hs
  obtain ⟨y,hy,hmax⟩ := s₀.exists_max_image (fun y => |y-x|) ⟨w,hw⟩
  have hp := (abs_pos.mpr (sub_ne_zero.mpr hn)).trans_le (hmax w hw)
  have hyx := sub_ne_zero.mp (abs_pos.mp hp)
  let s := insert x (s₀.erase y)
  have hne : s.Nonempty := ⟨x,Finset.mem_insert_self _ _⟩
  let l := s.min' hne
  let r := s.max' hne
  have hi (v) (hv : v ∈ s) : v ∈ Icc l r :=
    ⟨s.min'_le _ hv,s.le_max' _ hv⟩
  have hj (v) (hv : v ∈ s₀.erase y) : v ∈ Icc l r := hi v (Finset.mem_insert_of_mem hv)
  have hk (v) (hv : v ∈ s) : v ≠ y ∧ |v-x| ≤ |y-x| := by
    rcases Finset.mem_insert.mp hv with hv|hv
    · subst v
      exact ⟨hyx.symm,by simp⟩
    exact ⟨(Finset.mem_erase.mp hv).1,hmax _ (Finset.mem_erase.mp hv).2⟩
  refine ⟨y,hy,l,r,?_⟩
  have hx := hi x (Finset.mem_insert_self _ _)
  rcases lt_or_gt_of_ne hyx with h|h
  · have hl : l ∈ s := s.min'_mem _
    refine ⟨l,hx,hj,hl,Or.inl ⟨rfl,?_⟩⟩
    obtain ⟨hn',hl'⟩ := hk l hl
    rw [abs_of_neg (sub_neg.mpr h)] at hl'
    exact lt_of_le_of_ne (by linarith [(abs_le.mp hl').1]) hn'.symm
  have hr : r ∈ s := s.max'_mem _
  refine ⟨r,hx,hj,hr,Or.inr ⟨rfl,?_⟩⟩
  obtain ⟨hn',hr'⟩ := hk r hr
  rw [abs_of_pos (sub_pos.mpr h)] at hr'
  exact lt_of_le_of_ne (by linarith [(abs_le.mp hr').2]) hn'

def ramp (l r y : ℝ) : Line :=
  ⟨fun v => (v-clamp l r v)/(y-clamp l r y),by unfold clamp;fun_prop⟩

def combine (l r y : ℝ) (p : Line × ℝ) := p.1 + p.2 • ramp l r y

def joined (l r y z : ℝ) (w : Duo) := combine l r y (pin l r w.1,Drift.gap z y w.2)

@[fun_prop] theorem measurable_combine (l r y : ℝ) : Measurable (combine l r y) := by
  unfold combine;fun_prop

@[fun_prop] theorem measurable_joined (l r y z : ℝ) : Measurable (joined l r y z) := by
  unfold joined;fun_prop

theorem Endpoint.clamped (h : Endpoint x y l r z s₀) : clamp l r y = z ∧ y ≠ z := by
  have h₀ := h.pivot.1.trans h.pivot.2
  rcases h.side with ⟨rfl,hy⟩|⟨rfl,hy⟩
  · exact ⟨by rw [clamp,max_eq_right hy.le,min_eq_left h₀],hy.ne⟩
  exact ⟨by rw [clamp,max_eq_left (h₀.trans hy.le),min_eq_right hy.le],hy.ne'⟩

theorem joined_inside (hv : v ∈ Icc l r) (y z : ℝ) (w : Duo) :
    joined l r y z w v = w.1 v - w.1 l := by
  simp only [joined,combine,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
    pin_inside hv,ramp,ContinuousMap.coe_mk,clamp,max_eq_left hv.1,min_eq_left hv.2,
    sub_self,zero_div,mul_zero,add_zero]

theorem Endpoint.outside (h : Endpoint x y l r z s₀) (w : Duo) :
    joined l r y z w y = w.1 z - w.1 l + Drift.gap z y w.2 := by
  rw [joined,combine,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
    pin_apply,h.clamped.1]
  simp only [ramp,ContinuousMap.coe_mk,h.clamped.1,div_self (sub_ne_zero.mpr h.clamped.2),
    mul_one]

theorem Endpoint.ordered (h : Endpoint x y l r z s₀) {v w : Duo}
    (ho : Ordered x s₀ v.1 w.1) (hg : Drift.gap z y v.2 ≤ Drift.gap z y w.2) :
    Ordered x (insert y s₀) (joined l r y z v) (joined l r y z w) := by
  intro i hi
  rw [joined_inside h.pivot,joined_inside h.pivot]
  rcases Finset.mem_insert.mp hi with rfl|hi
  · rw [h.outside,h.outside]
    have hz : v.1 z - v.1 x ≤ w.1 z - w.1 x := by
      rcases Finset.mem_insert.mp h.anchor with hz|hz
      · simp [hz]
      exact ho _ hz
    linarith
  rw [joined_inside (h.inside _ hi),joined_inside (h.inside _ hi),
    sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  exact ho _ hi

end Association

end
end KPZ.Jump
