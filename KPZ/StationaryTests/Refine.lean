module

public import KPZ.StationaryTests.Basic

@[expose] public section

namespace KPZ.StationaryTests

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Equilibrium Profiles Calibration Interpolation KPZDirectedLandscape
open Mixing (phase size)
open StationaryLimit (interval)
open Response (NormBound)
open scoped Intrinsic
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {σ : LineLaw} {m κ : ℕ → ℕ}
  {A W : Curve} {ν : FieldLaw} {ι : Type} {a b d : ℝ} {V : ℝ≥0}

open Mixing (Earlier extend characteristic)

variable {φ : Line → ℝ}

private def Refined (a : ℝ) (φ : Line → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (l r θ : ι → ℝ),
    (∀ i, l i < r i ∧ r i ≤ a) ∧
    (Pairwise fun i j => r i ≤ l j ∨ r j ≤ l i) ∧
      φ = fun f => ∑ i, θ i * Mixing.gap (l i) (r i) f

private theorem append {l r : ι → ℝ}
    (hx : ∀ i, l i < r i ∧ r i ≤ a) (hp : Pairwise fun i j => r i ≤ l j ∨ r j ≤ l i)
    (hab : a < b) :
    (∀ i : Option ι, i.elim a l < i.elim b r ∧ i.elim b r ≤ b) ∧
    (Pairwise fun i j : Option ι => i.elim b r ≤ j.elim a l ∨ j.elim b r ≤ i.elim a l) := by
  constructor
  · rintro (_|i)
    · exact ⟨hab,le_rfl⟩
    exact ⟨(hx i).1,(hx i).2.trans hab.le⟩
  rintro (_|i) (_|j) hij
  · exact (hij rfl).elim
  · exact Or.inr (hx j).2
  · exact Or.inl (hx i).2
  exact hp (fun he => hij (congrArg some he))

private theorem Refined.next (h : Refined a φ) (hab : a ≤ b) (t : ℝ) :
    Refined b (extend φ t a b) := by
  rcases hab.eq_or_lt with rfl|hab
  · rwa [Mixing.extend_self]
  obtain ⟨ι,_,l,r,θ,hx,hp,rfl⟩ := h
  obtain ⟨hx',hp'⟩ := append hx hp hab
  refine ⟨Option ι,inferInstance,(fun i => i.elim a l),(fun i => i.elim b r),
    (fun i => i.elim t θ),hx',hp',?_⟩
  funext f
  rw [Fintype.sum_option,add_comm]
  rfl

private def charge (a : ℝ) (S : Finset ℝ) (w : ℝ → ℝ) (f : Line) :=
  ∑ y ∈ S, w y * Mixing.gap y a f

private theorem refine_charge (S : Finset ℝ) (w : ℝ → ℝ) (h : ∀ y ∈ S, y ≤ a) :
    Refined a (charge a S w) := by
  induction S using Finset.induction_on_max generalizing a with
  | empty =>
    exact ⟨Empty,inferInstance,fun _ => 0,fun _ => 0,fun _ => 0,by simp,
      fun i => isEmptyElim i,by ext; simp [charge]⟩
  | insert b S hb ih =>
    have h₀ : b ∉ S := fun hx => (hb _ hx).false
    have hba := h b (Finset.mem_insert_self _ _)
    have hs := ih (a := b) (fun y hy => (hb y hy).le)
    have he : charge a (insert b S) w =
        extend (charge b S w) (w b + ∑ y ∈ S, w y) b a := by
      funext f
      have hsum : (∑ y ∈ S, w y * Mixing.gap y a f) =
          ∑ y ∈ S, (w y * Mixing.gap y b f + w y * Mixing.gap b a f) := by
        apply Finset.sum_congr rfl
        intro y _
        unfold Mixing.gap
        ring
      rw [charge,Finset.sum_insert h₀,hsum,Finset.sum_add_distrib,← Finset.sum_mul]
      unfold Mixing.extend charge
      ring
    rw [he]
    exact hs.next hba _

private theorem refine_earlier (h : Earlier a φ) : Refined a φ := by
  obtain ⟨ι,_,l,r,θ,hx,rfl⟩ := h
  let S := Finset.univ.image l ∪ Finset.univ.image r
  have hl (i) : l i ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem l (Finset.mem_univ i))
  have hr (i) : r i ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem r (Finset.mem_univ i))
  have hS : ∀ y ∈ S, y ≤ a := by
    intro y hy
    rcases Finset.mem_union.mp hy with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (hx i).1
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (hx i).2
  let w := fun y => ∑ i, ((if l i = y then θ i else 0) - (if r i = y then θ i else 0))
  suffices charge a S w = (fun f => ∑ i, θ i * Mixing.gap (l i) (r i) f) from
    this ▸ refine_charge S w hS
  funext f
  simp only [charge,w,Finset.sum_mul,sub_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq,ite_eq_left (hl i),ite_eq_left (hr i)]
  unfold Mixing.gap
  ring

theorem Separated.factor (h : Separated σ) (hφ : Earlier a φ) (hab : a < b) (t : ℝ) :
    characteristic σ (extend φ t a b) =
      characteristic σ φ * characteristic σ (fun f => t * Mixing.gap a b f) := by
  obtain ⟨ι,_,l,r,θ,hx,hp,rfl⟩ := refine_earlier hφ
  obtain ⟨hx',hp'⟩ := append hx hp hab
  have he := h (fun i : Option ι => i.elim a l) (fun i => i.elim b r)
    (fun i => i.elim t θ) (fun i => (hx' i).1) hp'
  rw [Fintype.prod_option,mul_comm] at he
  unfold characteristic
  rw [h l r θ (fun i => (hx i).1) hp]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  refine ae_of_all _ fun f => ?_
  dsimp only
  rw [Fintype.sum_option,add_comm]
  rfl

end
end KPZ.StationaryTests
