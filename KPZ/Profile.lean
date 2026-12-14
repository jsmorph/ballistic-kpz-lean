module

public import KPZ.Vertical

@[expose] public section

namespace KPZ

open Real
noncomputable section

def profile (a : ℝ) : ℝ := sSup {b : ℝ | 0 ≤ b ∧ shape a b ≤ 1}

theorem profile_bound (a : ℝ) : speed ∈ upperBounds {b : ℝ | 0 ≤ b ∧ shape a b ≤ 1} := by
  intro b hb
  have h := (div_le_iff₀ speed_pos).mp ((shape_lower_y a hb.1).trans hb.2)
  simpa using h

theorem le_profile {a b : ℝ} (hb : 0 ≤ b) (h : shape a b ≤ 1) : b ≤ profile a :=
  le_csSup ⟨speed,profile_bound a⟩ ⟨hb,h⟩

theorem profile_lower {a : ℝ} (ha : |a| ≤ 1) : 1-|a| ≤ profile a := by
  have h := sub_nonneg.mpr ha
  exact le_profile h ((shape_upper a h).trans (by linarith))

theorem profile_nonneg {a : ℝ} (ha : |a| ≤ 1) : 0 ≤ profile a :=
  (sub_nonneg.mpr ha).trans (profile_lower ha)

theorem shape_profile {a : ℝ} (ha : |a| ≤ 1) : shape a (profile a) = 1 := by
  have hn := profile_nonneg ha
  apply le_antisymm
  · have h : profile a ≤ profile a + 1 - shape a (profile a) := by
      refine csSup_le ⟨0,le_rfl,by simpa [shape_horizontal] using ha⟩ ?_
      intro b hb
      have hm := le_profile hb.1 hb.2
      have hl := (abs_le.mp (shape_lipschitz a a hn hb.1)).2
      rw [sub_self,abs_zero,abs_of_nonneg (sub_nonneg.mpr hm)] at hl
      linarith [hb.2]
    linarith
  · by_contra! h
    let b := profile a + (1 - shape a (profile a))
    have hd : profile a < b := lt_add_of_pos_right _ (sub_pos.mpr h)
    have hl := (abs_le.mp (shape_lipschitz a a (hn.trans hd.le) hn)).2
    rw [sub_self,abs_zero,abs_of_pos (sub_pos.mpr hd)] at hl
    apply hd.not_ge
    exact le_profile (hn.trans hd.le) (by unfold b at *; linarith)

theorem profile_max {a : ℝ} (ha : |a| ≤ 1) :
    IsGreatest {b : ℝ | 0 ≤ b ∧ shape a b ≤ 1} (profile a) :=
  ⟨⟨profile_nonneg ha,(shape_profile ha).le⟩,fun _ hb => le_profile hb.1 hb.2⟩

theorem profile_upper {a : ℝ} (ha : |a| ≤ 1) : profile a ≤ speed :=
  profile_bound a (profile_max ha).1

theorem profile_zero : profile 0 = speed := by
  have h := shape_profile (a := 0) (by simp)
  rw [vertical_eq (profile_nonneg (by simp)),div_eq_iff speed_pos.ne',one_mul] at h
  exact h

theorem profile_even (a : ℝ) : profile (-a) = profile a := by
  unfold profile
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq]
  by_cases h : 0 ≤ b <;> simp [h,shape_even]

theorem profile_concave : ConcaveOn ℝ (Set.Icc (-1) 1) profile := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb he
  have hx' := abs_le.mpr hx
  have hy' := abs_le.mpr hy
  have h := shape_convex.2 (x := (x,profile x)) (y := (y,profile y))
    (profile_nonneg hx') (profile_nonneg hy') ha hb he
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    shape_profile hx',shape_profile hy',mul_one,he] at h
  exact le_profile (add_nonneg (mul_nonneg ha (profile_nonneg hx'))
    (mul_nonneg hb (profile_nonneg hy'))) h

def scoreShape (x t : ℝ) : ℝ := t * profile (x/t)

theorem scoreShape_zero (t : ℝ) : scoreShape 0 t = speed*t := by
  simp [scoreShape,profile_zero,mul_comm]

theorem scoreShape_spec {x t : ℝ} (ht : 0 < t) (h : |x| ≤ t) :
    t - |x| ≤ scoreShape x t ∧ scoreShape x t ≤ speed*t ∧ shape x (scoreShape x t) = t := by
  have hu : |x/t| ≤ 1 := by rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,one_mul]; exact h
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (profile_lower hu) ht.le)
    rw [abs_div,abs_of_pos ht,mul_sub,mul_one,mul_div_cancel₀ _ ht.ne']
  · rw [mul_comm speed]
    exact mul_le_mul_of_nonneg_left (profile_upper hu) ht.le
  · have he := shape_smul (x/t) (profile_nonneg hu) ht.le
    rw [shape_profile hu,mul_one,mul_div_cancel₀ _ ht.ne'] at he
    exact he

theorem shape_chord (x : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b * (shape x a - |x|) ≤ a * (shape x b - |x|) := by
  have hd := sub_nonneg.mpr hab
  have hb := ha.trans hab
  have h := shape_subadd ((b-a)*x) (a*x)
    (mul_nonneg hd (le_refl (0 : ℝ))) (mul_nonneg ha hb)
  rw [shape_smul x le_rfl hd,shape_smul x hb ha,shape_horizontal,
    show (b-a)*x+a*x=b*x by ring, mul_zero,zero_add,mul_comm a b,shape_smul x ha hb] at h
  linarith

theorem chord_estimate {x t q : ℝ} (ht : 0 < t) (hq : q < 1) (hx : |x| ≤ q*t) :
    (0 < scoreShape x t) ∧ speed*(t-|x|) ≥ (1-q)*scoreShape x t ∧
      shape x (scoreShape x t) = t := by
  have h := mul_lt_of_lt_one_left ht hq
  obtain ⟨hl,hu,he⟩ := scoreShape_spec ht (hx.trans h.le)
  refine ⟨(sub_pos.mpr (hx.trans_lt h)).trans_le hl,?_,he⟩
  apply le_trans (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hq.le))
  nlinarith [mul_le_mul_of_nonneg_left hx speed_pos.le]

theorem chord_left {a x t q u : ℝ} (ht : 0 < t) (hq : q < 1) (hx : |x| ≤ q*t)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hd : speed*u ≤ (1-q)*(scoreShape x t-a)) :
    shape x a + u ≤ t := by
  obtain ⟨hs,he,hts⟩ := chord_estimate ht hq hx
  have hl := nonneg_of_mul_nonneg_right ((mul_nonneg speed_pos.le hu).trans hd) (sub_pos.mpr hq)
  have h := shape_chord x ha (sub_nonneg.mp hl)
  rw [hts] at h
  apply le_of_mul_le_mul_left _ hs
  have hm := mul_le_mul_of_nonneg_left hd hs.le
  have hn := mul_le_mul_of_nonneg_right he hl
  have ho : scoreShape x t * u ≤ (t-|x|)*(scoreShape x t-a) := by
    apply le_of_mul_le_mul_left _ speed_pos
    linarith
  linarith

theorem chord_right {a x t q u : ℝ} (ht : 0 < t) (hq : q < 1) (hx : |x| ≤ q*t)
    (hu : 0 ≤ u) (hd : speed*u ≤ (1-q)*(a-scoreShape x t)) :
    t + u ≤ shape x a := by
  obtain ⟨hs,he,hts⟩ := chord_estimate ht hq hx
  have hl := nonneg_of_mul_nonneg_right ((mul_nonneg speed_pos.le hu).trans hd) (sub_pos.mpr hq)
  have h := shape_chord x hs.le (sub_nonneg.mp hl)
  rw [hts] at h
  apply le_of_mul_le_mul_left _ hs
  have hm := mul_le_mul_of_nonneg_left hd hs.le
  have hn := mul_le_mul_of_nonneg_right he hl
  have ho : scoreShape x t * u ≤ (t-|x|)*(a-scoreShape x t) := by
    apply le_of_mul_le_mul_left _ speed_pos
    linarith
  linarith

end
end KPZ
