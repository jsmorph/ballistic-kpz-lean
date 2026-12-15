module

public import KPZ.SelectedPaths.Assumptions
public import KPZ.Local.Linear

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower Sharp

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω η : Inputs} {g : Grid}
  {i j k t : ℤ} {u v w : Vertex} {q A B h ζ δ ε : ℝ}

variable {f : Frame} {a b : Point} {r : Rule f} {l : Label f}

def portion (f : Frame) (p : Point) (t : ℤ) : ℝ :=
  max 0 (min 1 (((t:ℝ)-2*p.1)/(2*f.layers)))

def bias (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (R : ℕ) (t : ℤ) (ω : Inputs) :=
  ∑ j ∈ marks R, portion f (l.anchor a j) t * Local.bill Λ r l (l.anchor a j) ω

theorem bias_measurable (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (R : ℕ) (t : ℤ) :
    Measurable (bias Λ r l a R t) :=
  Finset.measurable_fun_sum _ fun _ _ => (bill_regular _ _ _ _).meas.const_mul _

theorem bias_uses (h : Scale f n m) (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point)
    (R : ℕ) (t : ℤ) : Uses (region l a R) (bias Λ r l a R t) := by
  intro ω η he
  refine Finset.sum_congr rfl fun j hj => congrArg (portion f (l.anchor a j) t * ·) ?_
  exact ((bill_uses h Λ r l _).mono ((box_mono h.drift.le (by decide : 101 ≤ 107)).trans
    (box_subset_region _ _ hj))) _ _ he

theorem bias_bound (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point)
    (R : ℕ) (t : ℤ) (ω : Inputs) : |bias Λ r l a R t ω| ≤ expense Λ r l a R ω := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [portion,abs_mul,abs_of_nonneg (le_max_left (0:ℝ) _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (max_le zero_le_one (min_le_left _ _))

theorem bias_translate (Λ : ℕ) (r : Rule f) (l : Label f) (a b : Point)
    (R : ℕ) (t : ℤ) (ω : Inputs) :
    bias Λ r l (a+b) R (t+2*b.1) ω = bias Λ r l a R t (Road.shift b ω) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [l.anchor_shift,bill_translate]
  simp only [portion,Prod.fst_add,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  ring_nf

private theorem portion_at (hu : l.Visits a ω u) (hf : 0 < f.layers) :
    portion f a u.height = fraction f a u := by
  have hv := hu.fraction_range hf
  exact (congrArg (max (0:ℝ)) (min_eq_right hv.2)).trans (max_eq_right hv.1)

private theorem portion_before (hf : 0 < f.layers) (hu : u.height ≤ 2*a.1) :
    portion f a u.height = 0 := by
  apply max_eq_left
  apply min_le_of_right_le
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (by exact_mod_cast hu)) (by positivity)

private theorem portion_after (hf : 0 < f.layers) (hu : 2*(a.1+f.layers) ≤ u.height) :
    portion f a u.height = 1 := by
  have he : 1 ≤ ((u.height:ℝ)-2*a.1)/(2*f.layers) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [show 2*((a.1:ℝ)+f.layers) ≤ u.height by exact_mod_cast hu]
  rw [portion,min_eq_left he,max_eq_right zero_le_one]

theorem portion_other (hf : 0 < f.layers) (hu : l.Visits (l.anchor a i) ω u)
    (hv : l.Visits (l.anchor a i) ω v) (hj : j ≠ i) :
    portion f (l.anchor a j) v.height = portion f (l.anchor a j) u.height := by
  obtain ⟨_,h₁,h₂⟩ := hu
  obtain ⟨_,h₃,h₄⟩ := hv
  rw [l.anchor_time] at h₁ h₂ h₃ h₄
  rcases lt_or_gt_of_ne hj with h|h
  · have he := mul_le_mul_of_nonneg_right (show j+1 ≤ i by omega) (Int.natCast_nonneg f.layers)
    rw [add_mul,one_mul] at he
    rw [portion_after hf,portion_after hf] <;> rw [l.anchor_time] <;> omega
  have he := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) (Int.natCast_nonneg f.layers)
  rw [add_mul,one_mul] at he
  rw [portion_before hf,portion_before hf] <;> rw [l.anchor_time] <;> omega

theorem bias_piece (hf : 0 < f.layers) (Λ : ℕ) (r : Rule f)
    (hu : l.Visits (l.anchor a i) ω u) (hv : l.Visits (l.anchor a i) ω v) (hi : i ∈ marks R) :
    bias Λ r l a R v.height ω - bias Λ r l a R u.height ω =
      (fraction f (l.anchor a i) v - fraction f (l.anchor a i) u) *
        Local.bill Λ r l (l.anchor a i) ω := by
  rw [bias,bias,← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i hi]
  · rw [portion_at hu hf,portion_at hv hf,sub_mul]
  intro j _ hj
  rw [portion_other hf hu hv hj,sub_self]

theorem bias_along (hf : 0 < f.layers) (Λ : ℕ) (r : Rule f)
    (hu : Through ((l.route a).site ω) u) (hv : Through ((l.route a).site ω) v)
    (he : u.height ≤ v.height) (ha : InWindow f a R u) (hb : InWindow f a R v) :
    Along Λ ω.1 ((l.route a).site ω) u v
      (localValue Λ r l a v ω + bias Λ r l a R v.height ω -
        (localValue Λ r l a u ω + bias Λ r l a R u.height ω)) := by
  have aux {u v : Vertex} (hu : Through ((l.route a).site ω) u)
      (hv : l.Visits (l.anchor a (index f a u)) ω v)
      (he : u.height ≤ v.height) (ha : InWindow f a R u)
      (hg : GAt Λ r l (l.anchor a (index f a u)) v ω = localValue Λ r l a v ω) :
      Along Λ ω.1 ((l.route a).site ω) u v
        (localValue Λ r l a v ω + bias Λ r l a R v.height ω -
          (localValue Λ r l a u ω + bias Λ r l a R u.height ω)) := by
    have hu' := Label.visit_index hf hu
    obtain ⟨q,hq,hq'⟩ := hu'.along hv he Λ r
    rw [l.route_anchor] at hq
    rw [hg,← bias_piece hf Λ r hu' hv (index_mem hf ha)] at hq'
    convert hq using 1
    unfold localValue at *
    linarith only [hq']
  generalize hd : (v.height-u.height).toNat = d
  induction d using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    rcases (index_monotone hf a he).eq_or_lt with hi|hi
    · exact aux hu (hi.symm ▸ Label.visit_index hf hv) he ha (by rw [hi]; rfl)
    let w := l.vertex (l.anchor a (index f a u+1)) ω
    obtain ⟨hp,hq⟩ := next_mark_between hf l ω hi
    have hw : l.Visits (l.anchor a (index f a u)) ω w := by
      unfold w
      rw [l.anchor_succ]
      exact l.visits_last _ _
    have hg : GAt Λ r l (l.anchor a (index f a u)) w ω = localValue Λ r l a w ω := by
      unfold w
      rw [localValue_mark hf,l.anchor_succ,GAt_last _ _ _ hf]
    have hs : (v.height-w.height).toNat < d := by
      change u.height < w.height at hp
      change w.height ≤ v.height at hq
      omega
    have hw' := ((l.visit_iff _ _ _ _).mp hw).1
    have h := (aux hu hw hp.le ha hg).append (ih _ hs hw' hq (ha.between hb hp.le hq) rfl)
    rwa [sub_add_sub_cancel'] at h

end
end KPZ.SelectedPaths.Arms
