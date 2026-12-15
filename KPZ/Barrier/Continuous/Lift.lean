module

public import KPZ.Barrier.Continuous.Basic

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Intervals HeightMoments Set Real
noncomputable section

variable {t τ : ℝ≥0} {n : ℕ} {S U : Set ℤ} {ξ : Timeline} {ω : Sample n}
  {D : Box} {x y : ℤ} {p : List ℕ} {r s R : ℝ}

variable {P : Track} {j : ℕ}

def times (t τ : ℝ≥0) : Set ℝ := cuts t ∪ range (fun i : ℕ => (i:ℝ)*τ)

theorem scheduled (t τ : ℝ≥0) (i : ℕ) : (i:ℝ)*τ ∈ times t τ := Or.inr ⟨i,rfl⟩

structure Good (t τ : ℝ≥0) (ξ : Timeline) : Prop where
  zero : ξ (0,0) = empty
  append : ∀ a ∈ times t τ, ∀ b ∈ times t τ, a ≤ b → ξ (0,b) = join (ξ (0,a),ξ (a,b))

theorem good (t τ : ℝ≥0) : ∀ᵐ ξ ∂process, Good t τ ξ := by
  have hc : (times t τ).Countable := (cuts_countable _).union (countable_range _)
  have hh : ∀ᵐ ξ ∂process, ∀ a ∈ times t τ, ∀ b ∈ times t τ, a ≤ b →
      ξ (0,b) = join (ξ (0,a),ξ (a,b)) := by
    refine (ae_ball_iff hc).mpr fun a ha => (ae_ball_iff hc).mpr fun b _ =>
      ae_all_iff.mpr fun hab => Intervals.concat ?_ hab
    rcases ha with ha|⟨i,rfl⟩
    · exact (cuts_sub _ ha).1
    positivity
  filter_upwards [inactive (le_refl 0),hh] with ξ hz he using ⟨hz,he⟩

theorem Good.length (h : Good t τ ξ) (ha : r ∈ times t τ) (hb : s ∈ times t τ)
    (hab : r ≤ s) (D : Box) : (ξ (0,r) D).length ≤ (ξ (0,s) D).length := by
  rw [h.append _ ha _ hb hab,join,List.length_append]
  exact Nat.le_add_right _ _

theorem Good.monotone (h : Good t τ ξ) (D : Box) (p : List ℕ) :
    MonotoneOn (ledger ξ D p) (times t τ) :=
  fun _ ha _ hb hab => earned_mono p (h.length ha hb hab D)

theorem Good.keep (h : Good t τ ξ)
    (hp : Itinerary (ξ (0,(j:ℝ)*τ) D) x y p) (q : List ℕ) (i : ℕ) (hi : i ≤ j) :
    ledger ξ D (p++q) (i*τ) = ledger ξ D p (i*τ) := by
  apply earned_append
  rw [hp.length]
  exact h.length (scheduled _ _ _) (scheduled _ _ _)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) τ.coe_nonneg) D

def Tracks (ξ : Timeline) (τ : ℝ≥0) (D : Box) (p : List ℕ) (P : Track) (j : ℕ) :=
  ∀ i k : ℕ, i ≤ k → k ≤ j →
    speed*((k:ℝ)-i)-(ledger ξ D p ((k:ℝ)*τ) - ledger ξ D p ((i:ℝ)*τ)) ≤ P.cost k - P.cost i

theorem Good.lift (h : Good t τ ξ) (hp : Trip D (fun i => rows n τ ξ i D) P)
    (j : ℕ) (hj : j ≤ n) :
    ∃ p, Itinerary (ξ (0,(j:ℝ)*τ) D) (P.site 0) (P.site j) p ∧ Tracks ξ τ D p P j := by
  induction j with
  | zero =>
    refine ⟨[],by rw [Nat.cast_zero,zero_mul,h.zero];exact .nil _,?_⟩
    intro i k hi hk
    rw [show i=0 by omega,show k=0 by omega]
    simp
  | succ j ih =>
    obtain ⟨p,hr,hf⟩ := ih (by omega)
    obtain ⟨m,hm,he⟩ := hp.2 ⟨j,hj⟩
    change P.cost (j+1)-P.cost j = speed-m at he
    obtain ⟨q,hq,hq'⟩ := itinerary_of_leg hm
    have hk := h.keep hr q
    have hh : Itinerary (ξ (0,↑(j+1:ℕ)*(τ:ℝ)) D) (P.site 0) (P.site (j+1)) (p++q) := by
      rw [h.append _ (scheduled t τ j) _ (scheduled t τ (j+1))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) τ.coe_nonneg)]
      exact hr.append hq
    refine ⟨p++q,hh,?_⟩
    intro i k hi hl
    rcases hl.eq_or_lt with rfl|hl
    · rcases hi.eq_or_lt with rfl|hi
      · simp
      have hi := Nat.le_of_lt_succ hi
      have hv := hf i j hi le_rfl
      rw [hk i hi,ledger,earned_end hh,List.sum_append,Nat.cast_succ,Nat.cast_add]
      rw [ledger,earned_end hr] at hv
      linarith only [he,hv,Nat.cast_le (α := ℝ) |>.mpr hq']
    have hl := Nat.le_of_lt_succ hl
    rw [hk k hl,hk i (hi.trans hl)]
    exact hf i k hi hl

private theorem round_inside {a b : ℝ} (hp : (0:ℝ) < τ) (hq : (τ:ℝ) ≤ 1)
    (ha : 0 ≤ a) (hb : b ≤ (n:ℝ)*τ) (hab : 2 < b-a) :
    ∃ i j : ℕ, i ≤ j ∧ j ≤ n ∧ a ≤ (i:ℝ)*τ ∧ (j:ℝ)*τ ≤ b ∧ b-a ≤ (j:ℝ)-i+2 := by
  let i := ⌈a/(τ:ℝ)⌉₊
  let j := ⌊b/(τ:ℝ)⌋₊
  have hi : a ≤ (i:ℝ)*τ := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hi' := (lt_div_iff₀ hp).mp (show (i:ℝ)-1 < a/(τ:ℝ) from
    sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (div_nonneg ha hp.le)))
  have hj : (j:ℝ)*τ ≤ b := (le_div_iff₀ hp).mp (Nat.floor_le
    (div_nonneg (by linarith : 0 ≤ b) hp.le))
  have hj' := (div_lt_iff₀ hp).mp (show b/(τ:ℝ) < (j:ℝ)+1 from Nat.lt_floor_add_one _)
  have hij : (i:ℝ) ≤ j := le_of_mul_le_mul_right (by linarith) hp
  refine ⟨i,j,Nat.cast_le.mp hij,Nat.cast_le.mp (le_of_mul_le_mul_right (hj.trans hb) hp),
    hi,hj,?_⟩
  linarith only [hj',hi',hq,mul_le_of_le_one_right (sub_nonneg.mpr hij) hq]

theorem Good.round (h : Good t τ ξ) (he : (n:ℝ)*τ=t) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hf : Tracks ξ τ D p P n) (hl : Low P 0 n r) :
    Under t (ledger ξ D p) (r + 2*speed) := by
  intro a ha b hb hab
  have hm := h.monotone D p
  rcases le_or_gt (b-a) 2 with hba|hba
  · linarith only [hm (Or.inl ha) (Or.inl hb) hab,hl.nonneg (Nat.zero_le _),
      mul_le_mul_of_nonneg_left hba speed_pos.le]
  obtain ⟨i,j,hij,hjn,hi,hj,hl'⟩ :=
    round_inside (n := n) (NNReal.coe_pos.mpr hτ) (by exact_mod_cast hτ' : (τ:ℝ) ≤ 1)
      (cuts_sub _ ha).1 ((cuts_sub _ hb).2.trans_eq he.symm) hba
  linarith only [hm (Or.inl ha) (scheduled _ _ _) hi,hm (scheduled _ _ _) (Or.inl hb) hj,
    mul_le_mul_of_nonneg_left hl' speed_pos.le,hf _ _ hij hjn,hl _ _ (Nat.zero_le _) hij hjn]

theorem from_grid (he : (n:ℝ)*τ=t) (hτ : 0 < τ) (hτ' : τ ≤ 1) (r : ℝ) (S U : Set ℤ) :
    ∀ᵐ ξ ∂process, Passage (rows n τ ξ) S U r → PassageAt t S U ξ (r+2*speed) := by
  filter_upwards [good t τ] with ξ h
  rintro ⟨D,P,hp,h₀,h₁,hl⟩
  obtain ⟨p,hr,hf⟩ := h.lift hp n le_rfl
  rw [he] at hr
  exact ⟨D,p,⟨_,h₀,_,h₁,hp.1 _ le_rfl,hr⟩,h.round he hτ hτ' hf hl⟩

theorem real_bad (he : (n:ℝ)*τ=t) (hτ : 0 < τ) (hτ' : τ ≤ 1) (r : ℝ) (S U : Set ℤ) :
    process.real {ξ | r+2*speed < clipped t S U ξ} ≤ (grid τ n).real {ω | ¬Passage ω S U r} := by
  refine ae_compare hτ (passage_measurable S U r).compl ?_
  filter_upwards [from_grid he hτ hτ' r S U] with ξ h hr hp
  exact (not_le.mpr hr) (h hp).bound

end

end KPZ.Barrier.RealTime
