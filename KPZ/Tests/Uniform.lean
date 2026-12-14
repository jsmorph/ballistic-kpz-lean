module

public import KPZ.Tests.Tails

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

def uniformBound (J P T R : ℕ) (h : ℝ) : ℝ :=
  let A := margin (R*T) P
  4*((3*|h| * R*T)^2+4*(savingBound J P A+4^2*max (budgetBound P A) 1))

theorem uniformBound_pos (J P T R : ℕ) (h : ℝ) : 0 < uniformBound J P T R h := by
  have := savingBound_pos J P (margin (R*T) P)
  unfold uniformBound
  dsimp only
  positivity

variable {c : Setup} {J P T R : ℕ} {S : Set ℤ} {j : ℤ} {w : List Point}

theorem margin_pos (R T P : ℕ) : 0 < margin (R*T) P := by unfold margin; omega

theorem Feasible.linear {ω : Inputs} {q : ℝ} (hv : Feasible c P T R ω j q) (h : ℝ) :
    |h*j| ≤ |h| * R*T := by
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hv.displacement (abs_nonneg _)

theorem plan_allowed (c : Setup) (hs : Spacing J P) (hr : 2 ≤ R)
    (ht : 3*P+2 ≤ T) (hj : j ∈ S) (hw : Plan J 0 (finish T j) w) :
    Allowed c P T R S := by
  intro ω
  obtain ⟨q,hq,_⟩ := Feasible.of_plan (c := c) hs hr ht hw ω
  exact ⟨j,hj,q,hq⟩

theorem plan_lower (c : Setup) (hs : Spacing J P) (hr : 2 ≤ R)
    (ht : 3*P+2 ≤ T) (hj : j ∈ S) (hw : Plan J 0 (finish T j) w) (h : ℝ) (ω : Inputs) :
    -(|h| * R*T) - c.chargeList P w ω ≤ value c P T R S h ω := by
  obtain ⟨q,hq,hb⟩ := Feasible.of_plan (c := c) hs hr ht hw ω
  exact (sub_le_sub (abs_le.mp (hq.linear h)).1 ((le_abs_self q).trans hb)).trans
    (hq.le_value hj h)

theorem plan_charge (c : Setup) (P : ℕ) (hr : 2 ≤ R) (hw : Plan J 0 (finish T j) w)
    (ω : Inputs) : c.chargeList P w ω ≤ c.localBudget P (margin (R*T) P) 0 ω := by
  have he := hw.cone
  have hRT := Nat.mul_le_mul_right T hr
  apply c.chargeList_localBudget hw
  · simp [Cone,past]
  simp only [Cone,finish,Prod.fst_zero,Prod.snd_zero,sub_zero,future,
    zero_add,zero_sub,abs_neg] at he ⊢
  unfold margin
  omega

def majorant (c : Setup) (P T R : ℕ) (h : ℝ) (ω : Inputs) :=
  let A := margin (R*T) P
  3*|h| * R*T+(c.saving P A 0 ω+4*c.localBudget P A 0 ω)

theorem majorant_tail (c : Setup) (hs : Spacing J P) (T R : ℕ) (h : ℝ) :
    Tail (inputs c.Λ) (majorant c P T R h) (uniformBound J P T R h) := by
  let A := margin (R*T) P
  have hY : Tail (inputs c.Λ) (c.saving P A 0) (savingBound J P A) :=
    fun _ hu => c.saving_tail hs (margin_pos _ _ _) 0 hu
  have hD : Tail (inputs c.Λ) (c.localBudget P A 0) (max (budgetBound P A) 1) :=
    Tail.of_power (p := 32) (fun _ hu => c.localBudget_tail _ _ _ hu) (by decide)
  exact (Tail.const _ _).add (hY.add (hD.scale (by norm_num : (0:ℝ) < 4)))

theorem select_bounds (ha : Allowed c P T R S) (hs : Spacing J P) (hr : 2 ≤ R)
    (ht : 3*P+2 ≤ T) (hj : j ∈ S) (hw : Plan J 0 (finish T j) w) (h : ℝ) (ω : Inputs) :
    |(select ha h).q ω| ≤ majorant c P T R h ω ∧
      |value c P T R S h ω| ≤ majorant c P T R h ω := by
  have hva := (select ha h).valid ω
  have hx := abs_le.mp (hva.linear h)
  have he := select_eq ha h ω
  have h₁ := hva.lower hs
  have h₂ := plan_lower c hs hr ht hj hw h ω
  have h₃ := plan_charge c P hr hw ω
  have h₄ := c.saving_nonneg P (margin (R*T) P) 0 ω
  have h₅ := c.localBudget_nonneg P (margin (R*T) P) 0 ω
  have h₆ : 0 ≤ |h| * (R:ℝ)*T := by positivity
  simp only [majorant,abs_le]
  constructor <;> constructor <;> linarith only [hx.1,hx.2,he,h₁,h₂,h₃,h₄,h₅,h₆]

theorem select_tail (ha : Allowed c P T R S) (hs : Spacing J P) (hr : 2 ≤ R)
    (ht : 3*P+2 ≤ T) (hj : j ∈ S) (hw : Plan J 0 (finish T j) w) (h : ℝ) :
    Tail (inputs c.Λ) (fun ω => |(select ha h).q ω|) (uniformBound J P T R h) ∧
    Tail (inputs c.Λ) (fun ω => |value c P T R S h ω|) (uniformBound J P T R h) := by
  have hu := majorant_tail c hs T R h
  exact ⟨hu.mono (fun ω => (select_bounds ha hs hr ht hj hw h ω).1),
    hu.mono (fun ω => (select_bounds ha hs hr ht hj hw h ω).2)⟩

theorem test_uniform (c : Setup) (hs : Spacing J P) (hr : 2 ≤ R) (ht : 3*P+2 ≤ T)
    (h : ℝ) {A : ℝ} (hA : 0 < A) :
    let a := select (allowed c hs hr ht) h
    (∫ ω, Lattice.high A |a.q ω| ∂inputs c.Λ) ≤ 2*uniformBound J P T R h/A ∧
    (∫ ω, Lattice.high A |X c P T R h ω| ∂inputs c.Λ) ≤ 2*uniformBound J P T R h/A := by
  obtain ⟨w,hw⟩ := backup_plan hs ht
  have ha := allowed c hs hr ht
  obtain ⟨hq,hX⟩ := select_tail ha hs hr ht (Set.mem_univ _) hw h
  have hm := (uniformBound_pos J P T R h).le
  exact ⟨(hq.high (select ha h).integrable_q.abs hm hA).2,
    (hX.high (ha.integrable h).abs hm hA).2⟩

end
end KPZ.Tests
