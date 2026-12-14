module

public import KPZ.Panels.Windows

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Junction Comparison Savings

variable {N T m d j : ℕ} {c : Setup} {X : ℤ → ℤ} {M u v : ℝ}
  {S : Finset Point}

def windowError (c : Setup) (X : ℤ → ℤ) (M : ℝ) (N m i : ℕ) :=
  excess M (segment c X (i*m) (min ((i+1)*m) N))

def endAt (N m i : ℕ) := min (i*m) N

theorem prefix_cover (hm : 0 ≤ M) (hl : 0 < m) (ht : m ≤ T) (σ : Signs (N/T+1))
    (hj : j ≤ N/m+1)
    (h : Cover (coords true (shearing T M σ)) (width M m d)
      (center c X (shearing T M σ) (endAt N m j)) u v S) :
    Cover (coords true (shearing T M σ)) (width M m d) (center c X (shearing T M σ) 0)
      (u+M*endAt N m j-signedMove c X T σ (endAt N m j)+
        8*(∑ i ∈ Finset.range j, windowError c X M N m i))
      (v+endAt N m j) (thick d (segment c X 0 (endAt N m j)) ∪ S) := by
  induction j generalizing u v S with
  | zero =>
    have h₀ : endAt N m 0 = 0 := by simp [endAt]
    rw [h₀] at h
    simpa only [h₀,Nat.cast_zero,mul_zero,add_zero,sub_zero,signedMove_zero,
      Finset.range_zero,Finset.sum_empty] using
      prepend hm (hl.trans_le ht) (le_refl 0) (Nat.zero_le N) (Nat.le_add_right 0 m) ht
        (excess_same c X 0 M) σ h
  | succ j ih =>
    have hj' := (Nat.le_div_iff_mul_le hl).mp (show j ≤ N/m by omega)
    have h₁ : endAt N m j = j*m := min_eq_left hj'
    have h₂ : j*m ≤ endAt N m (j+1) := le_min (Nat.mul_le_mul_right _ (Nat.le_succ j)) hj'
    have h₃ : endAt N m (j+1) ≤ j*m+m := by
      rw [← Nat.succ_mul]
      exact min_le_left _ _
    have h₄ : endAt N m (j+1) ≤ N := min_le_right _ _
    have hp := prepend hm (hl.trans_le ht) h₂ h₄ h₃ ht
      (show excess M (segment c X (j*m) (endAt N m (j+1))) ≤ windowError c X M N m j
        from le_rfl) σ h
    have hi := ih (by omega) (by rw [h₁]; exact hp)
    rw [h₁] at hi
    rw [thick_join (Nat.zero_le _) h₂,Finset.union_assoc,Finset.sum_range_succ]
    exact cover_mono hi (by linarith) (by linarith)

theorem full_cover (c : Setup) (X : ℤ → ℤ) (N d : ℕ) (hm : 0 ≤ M)
    (hl : 0 < m) (ht : m ≤ T) (σ : Signs (N/T+1)) :
    Cover (coords true (shearing T M σ)) (width M m d) 0
      (|(atRow c X 0:ℝ)|+M*N-signedMove c X T σ N+8*totalExcess c X M N m)
      N (cells c X N d) := by
  have h₀ : endAt N m (N/m+1) = N := min_eq_right
    (by rw [mul_comm]; exact (Nat.lt_mul_div_succ N hl).le)
  have h := prefix_cover hm hl ht σ (le_refl (N/m+1)) (c := c) (X := X) (d := d)
    (Cover.empty _ (le_refl (0:ℝ)) (le_refl (0:ℝ)))
  rw [h₀,zero_add,zero_add,Finset.union_empty] at h
  apply h.change_start
  · simp only [center,shearing_zero,Nat.cast_zero,Prod.fst_zero,sub_zero,totalExcess,windowError]
    linarith
  simp [center]

theorem sheared (c : Setup) (X : ℤ → ℤ) (N d : ℕ) (hm : 0 ≤ M)
    (hl : 0 < m) (ht : m ≤ T) {u : ℝ}
    (hb : |(atRow c X 0:ℝ)|+M*N-movement c X N T+8*totalExcess c X M N m ≤ u) :
    ∃ σ : Signs (N/T+1), Cover (coords true (shearing T M σ)) (width M m d) 0
      u (2*N) (trace c X N d).toFinset := by
  rw [trace_eq]
  refine ⟨matching c X N T,cover_mono (full_cover c X N d hm hl ht _) ?_ ?_⟩
  · linarith only [hb,matching_bound c X N (hl.trans_le ht)]
  linarith only [Nat.cast_nonneg (α := ℝ) N]

def slack (F : ℝ) := 1/(10*F^2)

theorem slack_pos {F : ℝ} (hF : 1 ≤ F) : 0 < slack F := by
  have : 0 < F := by linarith
  unfold slack
  positivity

theorem family_size {K r : ℕ} (N : ℕ) (hK : 0 < K) (hr : 0 < r) :
    (↑(N/(K*r)+1):ℝ) ≤ 1 + N/((K:ℝ)*r) := by
  rw [Nat.cast_add,Nat.cast_one,add_comm]
  apply add_le_add le_rfl
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self N (K*r)

theorem cover_event {F η : ℝ} (c : Setup) (X : Road.Inputs → ℤ → ℤ)
    (N d : ℕ) (hm : 0 ≤ M) (hF : 1 ≤ F) (hl : 0 < m) (ht : m ≤ T)
    (hb : ∀ ω, |(atRow c (X ω) 0:ℝ)| ≤ slack F*N)
    (hmv : (Road.inputs c.Λ).real {ω | movement c (X ω) N T < (M-slack F)*N} ≤ η/2)
    (hex : (Road.inputs c.Λ).real {ω | slack F*N < totalExcess c (X ω) M N m} ≤ η/2) :
    (Road.inputs c.Λ).real {ω | ¬∃ σ : Signs (N/T+1), Cover (coords true (shearing T M σ))
      (width M m d) 0 ((N:ℝ)/F^2) (2*N) (trace c (X ω) N d).toFinset} ≤ η := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hmv hex).trans_eq (add_halves _)))
  intro ω hω
  by_contra h
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt] at h
  apply hω
  apply sheared c (X ω) N d hm hl ht
  have he : (N:ℝ)/F^2 = 10*slack F*N := by
    have hf : 0 < F := by linarith
    unfold slack
    field_simp
  linarith only [h.1,h.2,hb ω,he]

end
end KPZ.Panels
