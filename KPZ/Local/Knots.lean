module

public import KPZ.Local.Switch

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

variable {f : Frame} {a : Point} {u : Vertex} {ω : Inputs} {l : Label f}

def index (f : Frame) (a : Point) (u : Vertex) :=
  (u.height-2*a.1) / (2*(f.layers:ℤ))

def InWindow (f : Frame) (a : Point) (R : ℕ) (u : Vertex) : Prop :=
  |u.height-2*a.1| ≤ R*(2*(f.layers:ℤ))

namespace Label

def anchor (l : Label f) (a : Point) (k : ℤ) := k • l.frame.period + a

theorem anchor_time (l : Label f) (a : Point) (k : ℤ) :
    (l.anchor a k).1 = k*f.layers + a.1 := by
  simp [anchor,Frame.period,l.layers]

theorem anchor_space (l : Label f) (a : Point) (k : ℤ) :
    (l.anchor a k).2 = k*l.frame.drift + a.2 := by simp [anchor,Frame.period]

theorem anchor_zero (l : Label f) (a : Point) : l.anchor a 0 = a := by simp [anchor]

theorem anchor_succ (l : Label f) (a : Point) (k : ℤ) :
    l.anchor a (k+1) = l.next (l.anchor a k) := by
  rw [anchor,anchor,next,add_smul,one_smul]
  abel

theorem anchor_add (l : Label f) (a : Point) (k j : ℤ) :
    l.anchor (l.anchor a k) j = l.anchor a (j+k) := by simp [anchor,add_smul,add_assoc]

theorem anchor_shift (l : Label f) (a b : Point) (k : ℤ) :
    l.anchor (a+b) k = l.anchor a k + b := by simp [anchor,add_assoc]

theorem anchor_flip (l : Label f) (a : Point) (k : ℤ) :
    l.flip.anchor (mirror a) k = mirror (l.anchor a k) := by
  have he : l.flip.frame.drift = -l.frame.drift := by
    rcases l with ⟨_,_|_⟩
    · rfl
    · exact (neg_neg _).symm
  refine Prod.ext ?_ ?_
  · exact (l.flip.anchor_time _ _).trans (l.anchor_time _ _).symm
  · rw [anchor_space,he]
    change _ = -(l.anchor a k).2
    rw [anchor_space]
    simp [mirror,add_comm]

theorem anchor_near (l : Label f) (hd : 0 ≤ f.drift) (a : Point) {k : ℤ} {R : ℕ}
    (hk : |k| ≤ R) : l.anchor a k ∈ box f a R := by
  have he : |l.frame.drift| = f.drift := by
    rcases l with ⟨_,_|_⟩ <;> simp [frame,Frame.flip,abs_of_nonneg hd]
  simp only [box,Set.mem_ofPred_eq,anchor_space,anchor_time,add_sub_cancel_right,
    abs_mul,he,Int.abs_natCast]
  exact ⟨mul_le_mul_of_nonneg_right hk (by positivity),mul_le_mul_of_nonneg_right hk hd⟩

theorem route_anchor (l : Label f) (a : Point) (k : ℤ) (ω : Inputs) :
    (l.route (l.anchor a k)).site ω = (l.route a).site ω := by
  induction k using Int.induction_on with
  | zero => rw [l.anchor_zero]
  | succ k ih => rw [l.anchor_succ,l.route_next,ih]
  | pred k ih =>
    rw [← l.route_next,← l.anchor_succ,sub_add_cancel]
    exact ih

theorem visit_iff (l : Label f) (a : Point) (k : ℤ) (ω : Inputs) (u : Vertex) :
    l.Visits (l.anchor a k) ω u ↔ Through ((l.route a).site ω) u ∧
      k*(2*(f.layers:ℤ)) ≤ u.height-2*a.1 ∧ u.height-2*a.1 ≤ (k+1)*(2*(f.layers:ℤ)) := by
  rw [Visits,route_anchor,anchor_time]
  apply and_congr_right
  intro
  rw [add_mul,k.mul_left_comm,one_mul]
  omega

theorem visit_index (hf : 0 < f.layers) (hu : Through ((l.route a).site ω) u) :
    l.Visits (l.anchor a (index f a u)) ω u := by
  have hp : 0 < 2*(f.layers:ℤ) := by positivity
  rw [visit_iff,index]
  exact ⟨hu,Int.ediv_mul_le _ hp.ne',le_of_lt (Int.lt_ediv_add_one_mul_self _ hp)⟩

end Label

theorem index_monotone (hf : 0 < f.layers) (a : Point) {u v : Vertex} (h : u.height ≤ v.height) :
    index f a u ≤ index f a v :=
  Int.ediv_le_ediv (by positivity) (sub_le_sub_right h _)

theorem index_bound (hf : 0 < f.layers) {R : ℕ} (hu : InWindow f a R u) :
    |index f a u| ≤ R := by
  have hp : 0 < 2*(f.layers:ℤ) := by positivity
  rw [InWindow,abs_le] at hu
  rw [index,abs_le,Int.le_ediv_iff_mul_le hp,neg_mul]
  refine ⟨hu.1,?_⟩
  have h := Int.ediv_le_ediv hp hu.2
  rwa [Int.mul_ediv_cancel _ hp.ne'] at h

def localValue (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (u : Vertex) :=
  GAt Λ r l (l.anchor a (index f a u)) u

theorem localValue_regular (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (u : Vertex) :
    Regular Λ (localValue Λ r l a u) :=
  GAt_regular _ _ _ _ _

theorem index_limits (hf : 0 < f.layers) (a : Point) (u : Vertex) :
    index f a u * (2*(f.layers:ℤ)) ≤ u.height - 2*a.1 ∧
    u.height - 2*a.1 < (index f a u + 1) * (2*(f.layers:ℤ)) := by
  have hp : 0 < 2*(f.layers:ℤ) := by positivity
  exact ⟨Int.ediv_mul_le _ hp.ne',Int.lt_ediv_add_one_mul_self _ hp⟩

theorem index_mark (hf : 0 < f.layers) (l : Label f) (a : Point) (k : ℤ) (ω : Inputs) :
    index f a (l.vertex (l.anchor a k) ω) = k := by
  rw [index,Label.vertex,Vertex.height,l.anchor_time,
    show 2*(k*f.layers+a.1)-2*a.1 = k*(2*f.layers) by ring]
  exact Int.mul_ediv_cancel _ (by positivity)

theorem index_anchor (hf : 0 < f.layers) (l : Label f) (a : Point) (k : ℤ) (u : Vertex) :
    index f (l.anchor a k) u = index f a u - k := by
  rw [index,index,l.anchor_time,
    show u.height-2*(k*f.layers+a.1) = u.height-2*a.1 - k*(2*f.layers) by ring]
  exact Int.sub_mul_ediv_right _ _ (by positivity)

theorem localValue_anchor (hf : 0 < f.layers) (Λ : ℕ) (r : Rule f) (l : Label f)
    (a : Point) (k : ℤ) (u : Vertex) :
    localValue Λ r l (l.anchor a k) u = localValue Λ r l a u := by
  rw [localValue,localValue,index_anchor hf,l.anchor_add,sub_add_cancel]

theorem localValue_mark (hf : 0 < f.layers) (Λ : ℕ) (r : Rule f) (l : Label f)
    (a : Point) (k : ℤ) (ω : Inputs) :
    localValue Λ r l a (l.vertex (l.anchor a k) ω) ω = G Λ r l (l.anchor a k) ω := by
  rw [localValue,index_mark hf,GAt_first]

theorem localValue_translate (Λ : ℕ) (r : Rule f) (l : Label f) (a b : Point)
    (u : Vertex) (ω : Inputs) :
    localValue Λ r l (a+b) (u.shift b) ω = localValue Λ r l a u (shift b ω) := by
  have ht : (u.shift b).height = u.height+2*b.1 := by
    cases u <;> simp only [Vertex.shift,Vertex.height] <;> omega
  have hi : index f (a+b) (u.shift b) = index f a u := by
    rw [index,index,ht,Prod.fst_add]
    congr 1
    ring
  rw [localValue,localValue,hi,l.anchor_shift,GAt_translate]

theorem localValue_reflect (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point)
    (u : Vertex) (ω : Inputs) :
    localValue Λ r l.flip (mirror a) u.flip (flip ω) = localValue Λ r l a u ω := by
  have hi : index f (mirror a) u.flip = index f a u := by
    rw [index,index,show u.flip.height = u.height by cases u <;> rfl]
    rfl
  rw [localValue,localValue,hi,l.anchor_flip,GAt_reflect]

theorem localValue_bounded {n m : ℕ} (h : Scale f n m) (Λ : ℕ) (r : Rule f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Label f) (a : Point) (ω : Inputs) (u : Vertex),
      Through ((l.route a).site ω) u → |localValue Λ r l a u ω| ≤ C := by
  obtain ⟨D,hD,hd⟩ := correction_bounded h Λ r
  exact ⟨D,hD,fun _ _ _ _ hu => (hd _ _ _).2 _ (Label.visit_index (layers_pos h) hu)⟩

theorem localValue_uses {n m : ℕ} (h : Scale f n m) (Λ : ℕ) (r : Rule f)
    (l : Label f) (a : Point) (u : Vertex) :
    Uses (box f (l.anchor a (index f a u)) 101) (localValue Λ r l a u) := by
  apply GAt_uses h
  have hu := (index_limits (layers_pos h) a u).2
  rw [l.anchor_time]
  rw [add_mul,one_mul,mul_left_comm] at hu
  omega

end
end KPZ.Local
