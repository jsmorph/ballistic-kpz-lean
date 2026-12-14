module

public import KPZ.Activation.Events

@[expose] public section

namespace KPZ.Activation

open MeasureTheory ProbabilityTheory Set Penalty Road Local
open scoped Classical
noncomputable section

variable {Λ : ℕ} {S T : Set Point} {A B : Set Inputs} {q p : ℝ}
variable {k m : ℕ} {R : Fin k → Fin m → Set Point} {E : Fin k → Fin m → Set Inputs}
  {M δ : ℝ}

def hits (E : Fin k → Fin m → Set Inputs) := ⋂ i, ⋃ j, E i j

def chosen (E : Fin k → Fin m → Set Inputs) (v : Fin k → Fin m) := ⋂ i, E i (v i)

def hitProb (m : ℕ) (p : ℝ) := 1 - (1-p)^m

theorem hitProb_nonneg (m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) : 0 ≤ hitProb m p :=
  sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp') (sub_le_self _ hp))

theorem hitProb_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : (m:ℝ)*p ≤ M) :
    (m:ℝ)*p ≤ (1+M) * hitProb m p := by
  have h₁ := one_add_mul_le_pow (show -2 ≤ p by linarith) m
  have h₂ : (1+p)*(1-p) ≤ 1 := by nlinarith [sq_nonneg p]
  have h₃ : 0 ≤ 1-p := sub_nonneg.mpr hp'
  have h₄ : (1+(m:ℝ)*p) * (1-p)^m ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right h₁ (pow_nonneg h₃ _)).trans
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) h₂
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_le_add_right hm 1)
    (hitProb_nonneg m hp hp'))
  unfold hitProb
  linarith only [h₄]

structure Squares (Λ : ℕ) (S : Set Point) (R : Fin k → Fin m → Set Point)
    (E : Fin k → Fin m → Set Inputs) (p : ℝ) : Prop where
  events : ∀ i j, Event (R i j) (E i j)
  inside : ∀ i j, R i j ⊆ S
  separate : Pairwise fun a b : Fin k × Fin m => Disjoint (R a.1 a.2) (R b.1 b.2)
  prob : ∀ i j, (inputs Λ).real (E i j) = p

namespace Squares

variable (h : Squares Λ S R E p)
include h

theorem event : Event S (hits E) := by
  refine (Event.intersection fun i => Event.union (h.events i)).mono ?_
  exact iUnion_subset fun i => iUnion_subset fun j => h.inside i j

theorem groups : Pairwise fun i j => Disjoint (⋃ a, R i a) (⋃ b, R j b) := by
  intro i j hn
  refine disjoint_iUnion_left.mpr fun a => disjoint_iUnion_right.mpr fun b =>
    h.separate (i := (i,a)) (j := (j,b)) ?_
  simp [hn]

theorem chosen_prob (v : Fin k → Fin m) :
    (inputs Λ).real (chosen E v) = p^k := by
  have hd : Pairwise fun i j => Disjoint (R i (v i)) (R j (v j)) :=
    fun i j hij => h.separate (i := (i,v i)) (j := (j,v j)) (by simp [hij])
  rw [chosen,Event.prob_iInter (fun i => h.events i (v i)) hd]
  simp [h.prob]

theorem single (i : Fin k) :
    (inputs Λ).real (⋃ j, E i j) = hitProb m p := by
  have hd : Pairwise fun a b => Disjoint (R i a) (R i b) :=
    fun a b hab => h.separate (i := (i,a)) (j := (i,b)) (by simp [hab])
  have hc := Event.prob_iInter (fun j => (h.events i j).compl) hd Λ
  rw [← compl_iUnion,measureReal_compl (Event.union (h.events i)).meas,probReal_univ] at hc
  have he (j) : (inputs Λ).real (E i j)ᶜ = 1-p := by
    rw [measureReal_compl (h.events i j).meas,probReal_univ,h.prob]
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hc
  unfold hitProb
  linarith only [hc]

theorem hits_prob : (inputs Λ).real (hits E) = hitProb m p ^ k := by
  rw [hits,Event.prob_iInter (fun i => Event.union (h.events i)) h.groups]
  simp [h.single]

theorem exterior (hb : Event Sᶜ B) :
    (inputs Λ).real (B ∩ hits E) = (inputs Λ).real B * hitProb m p ^ k := by
  rw [hb.prob_inter h.event disjoint_compl_left,h.hits_prob]

end Squares

theorem hits_error (he : ∀ v, (inputs Λ).real (chosen E v ∩ Aᶜ) ≤ δ * p^k) :
    (inputs Λ).real (hits E ∩ Aᶜ) ≤ δ * ((m:ℝ)*p)^k := by
  have hs : hits E ∩ Aᶜ ⊆ ⋃ v, chosen E v ∩ Aᶜ := by
    rintro ω ⟨hw,hω⟩
    simp only [hits,mem_iInter,mem_iUnion] at hw
    choose v hv using hw
    exact mem_iUnion.mpr ⟨v,mem_iInter.mpr hv,hω⟩
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun v _ => he v).trans_eq ?_))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,mul_pow]
  ring

theorem Squares.conditional (h : Squares Λ S R E p) (ha : MeasurableSet A)
    (hp : 0 < p) (hp' : p ≤ 1) (hm : 0 < m) (hb : (m:ℝ)*p ≤ M) (hd : 0 ≤ δ)
    (hq : q ≤ ((m*p)/(1+M))^k/2)
    (he : ∀ v, (inputs Λ).real (chosen E v ∩ Aᶜ) ≤ δ * p^k) :
    (inputs Λ).real (low Λ S A q) ≤ 2 * δ * (1+M)^k := by
  let B := low Λ S A q
  have hs : B ∩ hits E ⊆ (B ∩ A) ∪ (hits E ∩ Aᶜ) := by
    rintro ω ⟨hx,hy⟩
    by_cases ha : ω ∈ A
    · exact Or.inl ⟨hx,ha⟩
    exact Or.inr ⟨hy,ha⟩
  have hui := (measureReal_mono (μ := inputs Λ) hs).trans
    ((measureReal_union_le _ _).trans (add_le_add (low_inter ha Λ S q) (hits_error he)))
  have hB : Event Sᶜ B := low_exterior ha Λ S q
  rw [h.exterior hB] at hui
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hb
  have hp₀ := hitProb_bound hp.le hp' hb
  have hy : (m*p)/(1+M) ≤ hitProb m p :=
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm (hitProb m p)]; exact hp₀)
  have hy' : 0 < hitProb m p := lt_of_lt_of_le (by positivity) hy
  have hq' : q ≤ hitProb m p ^ k / 2 :=
    hq.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hy _) (by norm_num))
  have hh := pow_le_pow_left₀ (by positivity) hp₀ k
  rw [mul_pow (1+M)] at hh
  apply le_of_mul_le_mul_right _ (pow_pos hy' k)
  linarith only [hui,mul_le_mul_of_nonneg_right hq' (measureReal_nonneg (μ := inputs Λ) (s := B)),
    mul_le_mul_of_nonneg_left hh hd]

end
end KPZ.Activation
