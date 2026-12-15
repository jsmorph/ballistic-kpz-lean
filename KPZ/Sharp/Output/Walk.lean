module

public import KPZ.Sharp.Meet

@[expose] public section

namespace KPZ.Sharp.Output

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Junction Panels Vertex

variable {Λ : ℕ} {z : Environment} {a b v w : Vertex} {p : List Vertex}
  {q : ℝ} {t x y : ℤ} {X : ℤ → ℤ}

theorem site_exists (h : Walk Λ z a b q p) (hl : a.height ≤ 2*t) (hu : 2*t ≤ b.height) :
    ∃ x, site t x ∈ a::p := by
  induction h with
  | nil a =>
    cases a with
    | site i x => exact ⟨x,by simp only [Vertex.height] at *; simp [show t = i by omega]⟩
    | mid => simp only [Vertex.height] at *; omega
  | @cons a d b r s p e h ih =>
    rcases hl.eq_or_lt with he|he
    · cases a with
      | site i x => exact ⟨x,by simp only [Vertex.height] at *; simp [show t = i by omega]⟩
      | mid => simp only [Vertex.height] at *; omega
    have hd : d.height ≤ 2*t := by cases e <;> simp only [Vertex.height] at * <;> omega
    obtain ⟨x,hx⟩ := ih hd hu
    exact ⟨x,List.mem_cons_of_mem _ hx⟩

theorem height_unique (h : Walk Λ z a b q p) (hv : v ∈ a::p) (hw : w ∈ a::p)
    (he : v.height = w.height) : v = w := by
  induction h with
  | nil a =>
    simp only [List.mem_singleton] at hv hw
    exact hv.trans hw.symm
  | cons e h ih =>
    rcases List.mem_cons.mp hv with rfl|hv' <;> rcases List.mem_cons.mp hw with rfl|hw'
    · rfl
    · exact ((e.increasing.trans_le (walk_between h _ hw').1).ne he).elim
    · exact ((e.increasing.trans_le (walk_between h _ hv').1).ne he.symm).elim
    exact ih hv' hw'

def Matches (X : ℤ → ℤ) : Vertex → Prop
  | .site t x => X t = x
  | .mid t k => X (t+1) = k ∨ X (t+1) = k+1

theorem matches_all (h : Walk Λ z a b q p) (hb : Matches X b)
    (hs : ∀ t x, site t x ∈ a::p → X t = x) : ∀ v ∈ a::p, Matches X v := by
  intro v hv
  obtain ⟨u,w,_,_,rfl,_,_,he⟩ := h.split hv
  cases he with
  | nil => exact hb
  | cons e _ =>
    cases e with
    | stay t x => exact hs _ _ hv
    | enter t x _ _ => exact hs _ _ hv
    | leave t k y hy =>
      have hx : X (t+1) = y := hs _ _ (by simp)
      rw [Matches,hx]
      exact hy

theorem matches_start (h : Walk Λ z a b q p) (ht : a.height < b.height)
    (hs : ∀ t x, site t x ∈ a::p → X t = x) : Matches X a := by
  cases h with
  | nil => exact (lt_irrefl _ ht).elim
  | cons e _ =>
    cases e with
    | stay => exact hs _ _ List.mem_cons_self
    | enter => exact hs _ _ List.mem_cons_self
    | leave t k y hy =>
      rw [Matches,hs _ _ (by simp : site (t+1) y ∈ _)]
      exact hy

theorem after_mono (h : a.height ≤ b.height) : after a ≤ after b := by
  have := before_after a
  have := before_after b
  omega

def costBetween (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) (i j : ℤ) :=
  travel Λ z X i (j-i).toNat

theorem costBetween_add (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) {i j k : ℤ}
    (hi : i ≤ j) (hj : j ≤ k) :
    costBetween Λ z X i k = costBetween Λ z X i j + costBetween Λ z X j k := by
  unfold costBetween
  rw [show (k-i).toNat = (j-i).toNat+(k-j).toNat by omega,travel_add,
    show i+↑(j-i).toNat = j by omega]

theorem costBetween_step (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) (t : ℤ) :
    costBetween Λ z X t (t+1) = stepCost Λ z t (X t) (X (t+1)) := by
  simp [costBetween,Road.travel]

theorem matched_arc (e : Arc Λ z a b q) (ha : Matches X a) (hb : Matches X b) :
    (∀ t, after a ≤ t → t < after b → |X (t+1)-X t| ≤ 1) ∧
    costBetween Λ z X (after a) (after b) ≤
      charge Λ a b q + overhead Λ b-overhead Λ a := by
  cases e with
  | stay t x =>
    simp only [Matches] at ha hb
    rw [after,after,costBetween_step,ha,hb,stepCost_stay]
    constructor
    · intro i hi hj; rw [show i = t by omega,ha,hb]; simp
    simp only [charge,duration_site,overhead,cost,Int.cast_add,Int.cast_one]
    exact le_of_eq (by ring)
  | enter t x k hx =>
    simp only [Matches] at ha hb
    rw [after,after,costBetween_step,ha]
    constructor
    · intro i hi hj; rw [show i = t by omega,ha,abs_le]; omega
    obtain ⟨u,hu,hq⟩ := (Step.cross (Λ := Λ) (z := z) (j := t) x k (X (t+1)) hx hb).dominated
    rw [stepCost,← hu,direction_move,cost]
    simp only [charge,duration,Vertex.height,overhead,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one]
    linarith only [hq]
  | leave t k y hy =>
    rw [after,after]
    constructor
    · intro i hi hj; omega
    simp only [costBetween,sub_self,Int.toNat_zero,travel_zero,charge,duration,Vertex.height,
      overhead,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one]
    exact le_of_eq (by ring)

theorem matched_cost (h : Walk Λ z a b q p) (hv : ∀ v ∈ a::p, Matches X v) :
    (∀ t, after a ≤ t → t < after b → |X (t+1)-X t| ≤ 1) ∧
    costBetween Λ z X (after a) (after b) ≤
      charge Λ a b q + overhead Λ b-overhead Λ a := by
  induction h with
  | nil a =>
    constructor
    · intro i hi hj; omega
    simp [costBetween,charge,duration]
  | @cons a d b r s p e h ih =>
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hv
    obtain ⟨hl,hr⟩ := matched_arc e ha (hb _ List.mem_cons_self)
    obtain ⟨hu,hw⟩ := ih hb
    constructor
    · intro t ht ht'
      exact (lt_or_ge t (after d)).elim (fun hd => hl _ ht hd) (fun hd => hu _ hd ht')
    rw [costBetween_add _ _ _ (after_mono e.increasing.le) (after_mono h.time),
      charge_append _ _ d]
    linarith only [hr,hw]

end
end KPZ.Sharp.Output
