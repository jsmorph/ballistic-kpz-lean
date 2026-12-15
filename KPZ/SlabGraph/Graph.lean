module

public import KPZ.SlabGraph.Marks

@[expose] public section

namespace KPZ.SlabGraph

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields BoxBounds Comparison.Endpoint
noncomputable section

variable {n s : ℕ} {a b A u v C D K q δ ε : ℝ} {x y : ℤ}

open Barrier
variable {m : ℕ} {ω : Slice}

open MarkedRows
variable {h z : ℤ}

variable {d : Fin n → ℤ}

def routes (n s : ℕ) (b : ℝ) (x : ℤ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n => band 0 (b*s)).filter (fun d => ∑ i, d i = x)

theorem mem_routes : d ∈ routes n s b x ↔ (∀ i, |(d i:ℝ)| ≤ b*s) ∧ (∑ i, d i) = x := by
  simp only [routes,Finset.mem_filter,Fintype.mem_piFinset,mem_band,sub_zero]

def place (h : ℤ) (d : Fin n → ℤ) (j : ℕ) :=
  h + ∑ i : Fin n, if i.val < j then d i else 0

@[simp] theorem place_zero (h : ℤ) (d : Fin n → ℤ) : place h d 0 = h := by simp [place]

theorem place_end (hd : d ∈ routes n s b x) (h : ℤ) : place h d n = h+x := by
  simp [place,(mem_routes.mp hd).2]

theorem place_step (h : ℤ) (d : Fin n → ℤ) (i : Fin n) :
    place h d (i.val+1) = place h d i.val + d i := by
  have hc (j : Fin n) : (if j.val < i.val+1 then d j else 0) =
      (if j.val < i.val then d j else 0) + if j = i then d j else 0 := by
    by_cases he : j = i
    · simp [he]
    rw [ite_eq_right he,add_zero]
    simp only [show j.val < i.val+1 ↔ j.val < i.val by omega]
  unfold place
  simp only [hc,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,add_assoc]

def bill (s m : ℕ) (a : ℝ) (h : ℤ) (d : Fin n → ℤ) (i : Fin n) (ξ : Slice) :=
  edge s m a (place h d i.val) (place h d (i.val+1)) ξ

def value (n s m : ℕ) (a b : ℝ) (h x : ℤ) (ω : Sample n) :=
  if hd : (routes n s b x).Nonempty then
    (routes n s b x).inf' hd (fun d => ∑ i, bill s m a h d i (ω i))
  else 0

@[fun_prop] theorem measurable_value (n s m : ℕ) (a b : ℝ) (h x : ℤ) :
    Measurable (value n s m a b h x) := by
  by_cases hs : (routes n s b x).Nonempty
  case neg =>
    convert (measurable_const (a := (0:ℝ)) : Measurable fun _ : Sample n => (0:ℝ)) using 1
    ext ω
    simp [value,hs]
  apply measurable_of_Iic
  intro r
  have he : value n s m a b h x ⁻¹' Set.Iic r = ⋃ d ∈ routes n s b x,
      {ω : Sample n | (∑ i, bill s m a h d i (ω i)) ≤ r} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_Iic,value,dite_eq_left hs,Finset.inf'_le_iff,
      Set.mem_iUnion,Set.mem_ofPred_eq,exists_prop]
  rw [he]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ =>
    measurableSet_le (by unfold bill; fun_prop) measurable_const

theorem value_le (hd : d ∈ routes n s b x) (h : ℤ) (ω : Sample n) :
    value n s m a b h x ω ≤ ∑ i, bill s m a h d i (ω i) := by
  rw [value,dite_eq_left (show (routes n s b x).Nonempty from ⟨d,hd⟩)]
  exact Finset.inf'_le _ hd

theorem attained (hm : (routes n s b x).Nonempty) (h : ℤ) (ω : Sample n) (m : ℕ) (a : ℝ) :
    ∃ d ∈ routes n s b x, value n s m a b h x ω = ∑ i, bill s m a h d i (ω i) := by
  rw [value,dite_eq_left hm]
  exact Finset.exists_mem_eq_inf' hm _

def Direction (n s : ℕ) (a b : ℝ) (x : ℤ) :=
  |(x:ℝ)| ≤ n * (widthAt s a / 16) ∧ |(x:ℝ)| ≤ n * (b*s/2)

theorem straight (hn : 1 ≤ n) (hs : 2 ≤ b*s) (hw : 16 ≤ widthAt s a)
    (hx : Direction n s a b x) :
    ∃ d ∈ routes n s b x, ∀ i, |(d i:ℝ)| ≤ widthAt s a / 8 := by
  let v := (x:ℝ)/n
  let y := fun i : ℕ => ⌊i*v⌋
  let d := fun i : Fin n => y (i.val+1) - y i.val
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₀ : y n = x := by unfold y v; rw [mul_div_cancel₀ _ hn'.ne',Int.floor_intCast]
  have h₁ : (∑ i, d i) = x := by
    rw [show (∑ i, d i) = _ from Fin.sum_univ_eq_sum_range (fun j => y (j+1)-y j) n,
      Finset.sum_range_sub,h₀]
    simp [y]
  have h₂ (i : Fin n) : |(d i:ℝ)| ≤ |v|+1 := by
    simp only [d,y,Int.cast_sub,Nat.cast_succ]
    rw [abs_le]
    constructor <;> linarith [Int.floor_le ((i.val:ℝ)*v),Int.floor_le ((i.val+1:ℝ)*v),
      Int.lt_floor_add_one ((i.val:ℝ)*v),Int.lt_floor_add_one ((i.val+1:ℝ)*v),
      le_abs_self v,neg_le_abs v]
  have h₃ : |v| ≤ widthAt s a/16 := by
    rw [show v = (x:ℝ)/n from rfl,abs_div,abs_of_pos hn',div_le_iff₀' hn']
    exact hx.1
  have h₄ : |v| ≤ b*s/2 := by
    unfold v
    rw [abs_div,abs_of_pos hn',div_le_iff₀' hn']
    exact hx.2
  exact ⟨d,mem_routes.mpr ⟨fun i => by linarith [h₂ i],h₁⟩,fun i => by linarith [h₂ i]⟩

end

end KPZ.SlabGraph
