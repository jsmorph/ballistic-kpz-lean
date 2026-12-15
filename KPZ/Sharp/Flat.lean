module

public import KPZ.Sharp.Coordinates
public import KPZ.Sharp.Second

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower

def Flat (g : Grid) (c : Setup) (X : ℤ → ℤ) (N : ℕ) (E : ℝ) : Prop :=
  ∃ F : ℕ → ℝ, Monotone F ∧ F 0 = 0 ∧ F N ≤ E ∧
    ∀ i j, i ≤ j → j ≤ N → ∀ v w, Here c X i j v → Here c X i j w →
      |ordinate g c w-ordinate g c v| ≤ F j-F i

variable {g : Grid} {c d : Setup} {X : ℤ → ℤ} {m N i j D : ℕ} {ε E : ℝ}
  {v w : Vertex}

theorem Flat.mono (h : Flat g c X N E) (he : E ≤ ε) : Flat g c X N ε := by
  obtain ⟨F,hm,h₀,h₁,h⟩ := h
  exact ⟨F,hm,h₀,h₁.trans he,h⟩

theorem ordinate_gap (g : Grid) (hv : Here c X i j v) (hw : Here c X i j w)
    (ht : v.height ≤ w.height) :
    ordinate g c v - ordinate g c w ≤ excess g.speed (Panels.segment c X i j)+6 := by
  have he := exactGap_le g.speed_pos.le hv hw
  rw [exactGap,abs_of_nonneg (sub_nonneg.mpr (time_mono c ht))] at he
  have hd : space c w-space c v - g.speed*(time c w-time c v) ≤
      excess g.speed (Panels.segment c X i j)+6 := by
    linarith only [he,g.speed_le,le_abs_self (space c w-space c v)]
  have h₁ := mul_le_mul_of_nonneg_left hd (half_pos g.remaining).le
  have h₂ := mul_le_of_le_one_left (show 0 ≤ excess g.speed (Panels.segment c X i j)+6
    from add_nonneg (excess_nonneg _ _) (by norm_num))
    (show (1-g.s)/2 ≤ 1 by linarith [g.s_pos])
  rw [ordinate_eq,ordinate_eq]
  linarith only [h₁,h₂]

def chargeGap (g : Grid) (c : Setup) (X : ℤ → ℤ) (N m i : ℕ) :=
  (prefixGap c X g.speed (N*m) m i + 6*i) / m

theorem chargeGap_bound (g : Grid) (h : d.f = c.f.mul m) (hm : 0 < m)
    (hi : i ≤ j) (hj : j ≤ N) (hv : Here d X i j v) (hw : Here d X i j w)
    (ht : v.height ≤ w.height) :
    ordinate g d v-ordinate g d w ≤ chargeGap g c X N m j-chargeGap g c X N m i := by
  rcases hi.eq_or_lt with rfl|hi
  · have h₁ := hv.1.unique hw.1 (by obtain ⟨_,ha,hb⟩ := hv; obtain ⟨_,hc,hd⟩ := hw; omega)
    rw [h₁,sub_self,sub_self]
  have he := ordinate_gap g (here_scale h hv) (here_scale h hw) ht
  have h₁ := prefixGap_diff c X g.speed (N*m) m hi.le
  have h₂ : endAt (N*m) m i = i*m :=
    min_eq_left (Nat.mul_le_mul_right _ (hi.le.trans hj))
  have h₃ : endAt (N*m) m j = j*m := min_eq_left (Nat.mul_le_mul_right _ hj)
  rw [h₂,h₃] at h₁
  unfold chargeGap
  rw [← sub_div,le_div_iff₀ (by positivity),mul_comm,mul_sub,scale_ordinate h hm,
    scale_ordinate h hm]
  have hp : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
  linarith only [he,h₁,hp]

theorem flat_of_charge {G : ℕ → ℝ}
    (he : ordinate g c (siteAt c X N) = ordinate g c (siteAt c X 0))
    (hb : 2*(G N-G 0) ≤ E)
    (h : ∀ i j, i ≤ j → j ≤ N → ∀ v w, Here c X i j v → Here c X i j w →
      v.height ≤ w.height → ordinate g c v-ordinate g c w ≤ G j-G i) :
    Flat g c X N E := by
  let H i := 2*G i + ordinate g c (siteAt c X i)
  have h₁ (i j) (hi : i ≤ j) (hj : j ≤ N) (v : Vertex) (hv : Here c X i j v) :
      ordinate g c (siteAt c X i)-(G j-G i) ≤ ordinate g c v ∧
      ordinate g c v ≤ ordinate g c (siteAt c X j)+(G j-G i) := by
    have ha := h i j hi hj _ _ (at_here c X le_rfl hi) hv hv.2.1
    have hb := h i j hi hj _ _ hv (at_here c X hi le_rfl) hv.2.2
    exact ⟨by linarith,by linarith⟩
  have h₂ (i j) (hi : i ≤ j) (hj : j ≤ N) (v w) (hv : Here c X i j v)
      (hw : Here c X i j w) :
      |ordinate g c w-ordinate g c v| ≤ H j-H i := by
    rw [abs_le]
    unfold H
    constructor <;> linarith only [h₁ i j hi hj v hv,h₁ i j hi hj w hw]
  refine ⟨fun i => H (min i N)-H 0,?_,by simp,?_,?_⟩
  · intro i j hij
    apply sub_le_sub_right
    have hi := min_le_min hij (le_refl N)
    have hx := at_here c X le_rfl hi
    exact sub_nonneg.mp ((abs_nonneg _).trans (h₂ _ _ hi (min_le_right _ _) _ _ hx hx))
  · simp only [min_self]
    unfold H
    rw [he]
    linarith only [hb]
  intro i j hi hj v w hv hw
  simp only [min_eq_left hj,min_eq_left (hi.trans hj),sub_sub_sub_cancel_right]
  exact h₂ _ _ hi hj _ _ hv hw

theorem flat_of_excess (h : d.f = c.f.mul m) (hm : 0 < m)
    (he : ordinate g d (siteAt d X N) = ordinate g d (siteAt d X 0))
    (hc : totalExcess c X g.speed (N*m) m ≤ ε*(↑(N*m):ℝ)) (hl : 1 ≤ ε*m) :
    Flat g d X N (14*ε*N) := by
  apply flat_of_charge (G := chargeGap g c X N m) he _
    (fun _ _ hi hj _ _ hv hw ht => chargeGap_bound g h hm hi hj hv hw ht)
  have h₁ := prefixGap_mono c X g.speed (N*m) m (Nat.le_succ N)
  have h₂ := prefixGap_total c X g.speed (N*m) hm
  rw [Nat.mul_div_cancel _ hm] at h₂
  rw [Nat.cast_mul] at hc
  have h₃ : prefixGap c X g.speed (N*m) m 0 = 0 := by simp [prefixGap]
  rw [chargeGap,chargeGap,h₃,Nat.cast_zero,mul_zero,add_zero,zero_div,sub_zero,
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [h₁,h₂,hc,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) N)]

theorem flat_scaled (h : Second g D m c d) (hm : 0 < m)
    (he : ordinate g d (siteAt d X N) = ordinate g d (siteAt d X 0))
    (hc : totalExcess c X g.speed (N*m) m ≤ ε*(↑(N*m):ℝ)) (hl : 1 ≤ ε*m) :
    Flat g d X N (14*ε*N) :=
  flat_of_excess h.frame hm he hc hl

end
end KPZ.Sharp
