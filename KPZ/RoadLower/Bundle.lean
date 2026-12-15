module

public import KPZ.Barrier.Slab
public import KPZ.Penalty.Law
public import KPZ.PressureBlocks.DyadLines

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Barrier

def bundle (d n : ℕ) (ω : Sample N) : Sample n := fun i => collapse (part (i.val*d) d ω)

theorem bundle_slab {d : ℕ} (hN : n*d ≤ N) (hi : i ≤ j) (hj : j ≤ n)
    (ω : Sample N) (D : Box) :
    slab i j (bundle d n ω) D = slab (i*d) (j*d) ω D := by
  induction j, hi using Nat.le_induction with
  | base => simp
  | succ j hj' ih =>
    have h := (Nat.mul_le_mul_right d hj).trans hN
    rw [slab_succ hj' hj,ih (by omega),slab_add (Nat.mul_le_mul_right d hj')
      (Nat.mul_le_mul_right d (Nat.le_succ j)) h]
    simp only [bundle,slab]
    rw [Nat.succ_mul j d,Nat.add_sub_cancel_left]

theorem bundle_append (n d : ℕ) (ω : Sample (n*d)) (η : Sample d) :
    bundle d (n+1) (Fin.append ω η) =
      Fin.append (bundle d n ω) (fun _ : Fin 1 => collapse η) := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [show Fin.last n = Fin.natAdd n (0:Fin 1) from rfl,Fin.append_right]
    simp [bundle,part_end]
  | cast i =>
    rw [show i.castSucc = Fin.castAdd 1 i from rfl,Fin.append_left]
    have h := Nat.mul_le_mul_right d i.isLt
    rw [Nat.succ_mul] at h
    simp only [bundle,Fin.val_castAdd,part_append h]

theorem bundle_law {d : ℕ} (τ : ℝ≥0) (hN : N = n*d) :
    MeasurePreserving (bundle d n) (grid τ N) (grid (d*τ) n) := by
  induction n generalizing N with
  | zero =>
    have he : (bundle d 0 : Sample N → _) = (fun _ => (Fin.elim0 : Sample 0)) :=
      funext fun _ => funext fun i => i.elim0
    rw [he]
    refine ⟨measurable_const,?_⟩
    have h : (fun _ : Sample 0 => (Fin.elim0 : Sample 0)) = id :=
      funext fun _ => funext fun i => i.elim0
    have ht := congrArg (fun f => Measure.map f (grid (d*τ) 0)) h
    simpa [Measure.map_const] using ht
  | succ n ih =>
    rw [Nat.succ_mul] at hN
    subst N
    have hh : MeasurePreserving (fun ω : Sample d => fun _ : Fin 1 => collapse ω)
        (grid τ d) (grid (d*τ) 1) := by
      have h := grid_eval (d*τ) (0:Fin 1)
      have he : (fun ω : Sample 1 => fun _ : Fin 1 => ω 0) = id :=
        funext fun ω => funext fun i => congrArg ω (Subsingleton.elim _ _)
      have ht : MeasurePreserving (fun ω : Slice => fun _ : Fin 1 => ω)
          (clocks (d*τ)) (grid (d*τ) 1) := by
        refine ⟨by fun_prop,?_⟩
        rw [← h.map_eq,Measure.map_map (by fun_prop) h.measurable]
        rw [Function.comp_def,he,Measure.map_id]
      exact ht.comp (collapse_grid τ d)
    have hm := (append_grid (d*τ) n 1).comp ((ih (N := n*d) rfl).prod hh)
    have hb : Measurable (bundle d (n+1) : Sample (n*d+d) → _) :=
      Measurable.of_eval fun i => (collapse_grid τ d).measurable.comp (measurable_part _ _)
    refine ⟨hb,?_⟩
    rw [← (append_grid τ (n*d) d).map_eq,Measure.map_map hb (append_grid τ (n*d) d).measurable]
    simp only [Function.comp_def,bundle_append]
    exact hm.map_eq


theorem bundle_rows (hΛ : 0 < Λ) (n : ℕ) (D : Box) :
    MeasurePreserving (fun ω => slices (bundle (Λ^10) n ω) D)
      (grid (Penalty.tau Λ) (n*Λ^10)) (law D n) := by
  have h := bundle_law (d := Λ^10) (n := n) (Penalty.tau Λ) rfl
  rw [Penalty.tau,Nat.cast_pow,mul_inv_cancel₀ (by positivity)] at h
  exact (grid_slices 1 n D).comp h

theorem round_times {d : ℕ} (hd : 0 < d) (hij : i ≤ j) (hj : j ≤ n*d) :
    ∃ p q : ℕ, p ≤ q ∧ q ≤ n ∧ p*d ≤ i ∧ j ≤ q*d ∧ (q-p)*d ≤ (j-i)+2*d := by
  let p := i/d
  let q := min n (j/d+1)
  have hp : p*d ≤ i := Nat.div_mul_le_self _ _
  have hp' : i < p*d+d := Nat.lt_div_mul_add hd
  have hq : j ≤ q*d := by
    rw [show q=min n (j/d+1) from rfl,min_mul_of_nonneg _ _ (Nat.zero_le _),le_min_iff]
    exact ⟨hj,by rw [add_mul,one_mul]; exact (Nat.lt_div_mul_add hd).le⟩
  have hq' : q*d ≤ j+d := by
    apply (Nat.mul_le_mul_right d (min_le_right n (j/d+1))).trans
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have h : p ≤ q := Nat.le_of_mul_le_mul_right (hp.trans (hij.trans hq)) hd
  exact ⟨p,q,h,min_le_left _ _,hp,hq,by rw [Nat.sub_mul]; omega⟩

theorem bundle_visit {d : ℕ} {S U : Set ℤ} {ω : Sample (n*d)}
    (hd : 0 < d) (hij : i ≤ j) (hj : j ≤ n*d) (hx : x ∈ S) (hy : y ∈ U)
    (h : Leg (slab i j ω D) x y k) :
    ∃ m : ℕ, m*d ≤ (j-i)+2*d ∧ Visit (slices (bundle d n ω) D) S U m k := by
  obtain ⟨p,q,hp,hq,hi,hj',ht⟩ := round_times hd hij hj
  have hN := Nat.mul_le_mul_right d hq
  let ξ := bundle d n ω
  let t := slices (part p (q-p) ξ) D
  have he : t.flatten = slab (p*d) (q*d) ω D := bundle_slab le_rfl hp hq ω D
  refine ⟨q-p,ht,t,?_,slices_length _ _,x,hx,y,hy,?_⟩
  · unfold t
    rw [slices_part (by omega)]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  rw [he,slab_add hi (hij.trans hj') hN,slab_add hij hj' hN]
  exact h.mono ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))

end
end KPZ.RoadLower
