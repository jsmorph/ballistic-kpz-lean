module

public import KPZ.Lattice.Maximum

@[expose] public section

namespace KPZ.Lattice

open Penalty
noncomputable section

variable {S T : Finset Point} {z x : Point} {L l : ℕ}

theorem step_symm (z x : Point) : step z x = step x z := by
  unfold step
  omega

theorem Tour.join (h : Tour z L S) (g : Tour x l T) :
    Tour z (2*L + step z x + l) (S ∪ T) := by
  induction h with
  | empty =>
    rw [Finset.empty_union]
    exact g.change_start (by omega)
  | @cons p q L n U _ _ hl ih =>
    rw [Finset.insert_union]
    apply ih.with_site
    have h₁ := step_triangle q p x
    rw [step_symm q p] at h₁
    omega

theorem Tour.translate (h : Tour z L S) (a : Point) :
    Tour (z+a) L (S.image (fun y => y+a)) := by
  induction h with
  | empty => rw [Finset.image_empty]; exact .empty _ _
  | @cons p q L n U _ _ hl ih =>
    rw [Finset.image_insert]
    apply ih.with_site
    simpa [step] using hl

def slot (L j : ℕ) : Point := (j*((2:ℤ)*L+1),0)

theorem slot_succ (L j : ℕ) :
    (slot L (j+1)).1 = (slot L j).1 + ((2:ℤ)*L+1) := by
  simp [slot,add_mul]

theorem slot_step (z : Point) (L j : ℕ) :
    step (z+slot L j) (z+slot L (j+1)) = 2*L+1 := by
  simp only [step,Prod.fst_add,Prod.snd_add,slot_succ,show ∀ j, (slot L j).2 = 0 from fun _ => rfl]
  omega

def greedy (z : Point) (L : ℕ) (f : Point → ℝ) :=
  maximum (ball z L) z L f

theorem repeat_greedy (z : Point) (L m j : ℕ) (f : Point → ℝ) :
    ∃ S, Tour (z+slot L j) (m*(4*L+1)) S ∧
      (∀ y ∈ S, (z+slot L j).1 - (L:ℤ) ≤ y.1) ∧
      ∑ y ∈ S, f y = ∑ k ∈ Finset.range m, greedy z L (fun y => f (y+slot L (j+k))) := by
  induction m generalizing j with
  | zero => exact ⟨∅,.empty _ _,by simp⟩
  | succ m ih =>
    obtain ⟨T,ht,hl,he⟩ := ih (j+1)
    obtain ⟨U,_,hu,hg⟩ := maximum_achieved (ball z L) z L (fun y => f (y+slot L j))
    let V := U.image (fun y => y+slot L j)
    have hv : Tour (z+slot L j) L V := hu.translate _
    have hh : ∀ y ∈ V, (y.1-(z+slot L j).1).natAbs ≤ L := by
      intro y hy
      have h := hv.near hy
      unfold step at h
      omega
    have hd : Disjoint V T := by
      apply Finset.disjoint_left.mpr
      intro y hy h'
      have ha := hl y h'
      simp only [Prod.fst_add,slot_succ] at ha
      specialize hh y hy
      rw [Prod.fst_add] at hh
      omega
    refine ⟨V ∪ T,(hv.join ht).mono ?_,?_,?_⟩
    · rw [slot_step,show (m+1)*(4*L+1)=m*(4*L+1)+(4*L+1) by ring]
      omega
    · intro y hy
      rcases Finset.mem_union.mp hy with hy|hy
      · specialize hh y hy
        omega
      have ha := hl y hy
      simp only [Prod.fst_add,slot_succ] at ha ⊢
      omega
    · rw [Finset.sum_union hd,he,Finset.sum_range_succ']
      unfold V greedy
      rw [Finset.sum_image (fun _ _ _ _ eq => add_right_cancel eq),← hg]
      rw [Nat.add_zero,add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [show j+(i+1)=j+1+i by omega]


theorem sum_copies (z : Point) (L m : ℕ) (f : Point → ℝ) :
    ∑ j ∈ Finset.range m, greedy z L (fun y => f (y+slot L j)) ≤ greedy z (m*(4*L+1)) f := by
  obtain ⟨S,h,_,he⟩ := repeat_greedy z L m 0 f
  have hs : slot L 0 = 0 := by simp [slot]
  simp only [hs,add_zero,zero_add] at h he
  rw [← he]
  exact h.le_maximum h.subset_ball _

open MeasureTheory Filter

theorem greedy_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Point → Ω → ℝ} {M : ℝ} (hZ : ∀ y, Measurable (Z y))
    (hb : ∀ y ω, Z y ω ≤ M) (z : Point) (L : ℕ) :
    Integrable (fun ω => greedy z L (fun y => Z y ω)) μ := by
  have hm : Measurable (fun ω => greedy z L (fun y => Z y ω)) :=
    measurable_maximum (Z := Z) (fun y _ => hZ y) z L
  apply (integrable_const (((L+1:ℕ):ℝ) * |M|)).mono_nonneg hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => maximum_nonneg _ _ _ _)
  apply Eventually.of_forall
  intro ω
  apply maximum_le
  intro S _ h
  refine (Finset.sum_le_card_nsmul S _ |M| (fun y _ => (hb y ω).trans (le_abs_self _))).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.card) (abs_nonneg _)

theorem remove_offset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Z : Point → Ω → ℝ) (z : Point) {A D : ℝ}
    (hi : ∀ L a, Integrable (fun ω => greedy z L (fun y => Z (y+a) ω)) μ)
    (ht : ∀ L a, ∫ ω, greedy z L (fun y => Z (y+a) ω) ∂μ =
      ∫ ω, greedy z L (fun y => Z y ω) ∂μ)
    (hb : ∀ᶠ n : ℕ in atTop, ∫ ω, greedy z n (fun y => Z y ω) ∂μ ≤ A*n+D)
    (L : ℕ) :
    ∫ ω, greedy z L (fun y => Z y ω) ∂μ ≤ A*(4*L+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  let G (n : ℕ) (a : Point) (ω : Ω) := greedy z n (fun y => Z (y+a) ω)
  have h (m : ℕ) (hm : N ≤ m) :
      m * (∫ ω, greedy z L (fun y => Z y ω) ∂μ) ≤ A*(m*(4*L+1))+D := by
    have h₁ := integrable_finsetSum (Finset.range m)
      (f := fun i => G L (slot L i)) fun i _ => hi L _
    have h₂ : Integrable (fun ω => greedy z (m*(4*L+1)) (fun y => Z y ω)) μ := by
      simpa only [add_zero] using hi (m*(4*L+1)) 0
    have hs := integral_mono h₁ h₂ (fun ω => sum_copies z L m (fun y => Z y ω))
    have hu := hs.trans (hN _ (hm.trans (Nat.le_mul_of_pos_right m (by omega))))
    rw [integral_finsetSum _ (f := fun i => G L (slot L i)) (fun i _ => hi L _)] at hu
    simpa only [G,ht,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul,
      Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using hu
  by_contra! hh
  let d := (∫ ω, greedy z L (fun y => Z y ω) ∂μ) - A*(4*L+1)
  have hd : 0 < d := sub_pos.mpr hh
  obtain ⟨k,hk⟩ := exists_nat_gt (D/d)
  have hu := (div_lt_iff₀ hd).mp (hk.trans_le (Nat.cast_le.mpr (Nat.le_add_right k N)))
  unfold d at hu
  linarith only [hu,h (k+N) (Nat.le_add_left _ _)]

end
end KPZ.Lattice
