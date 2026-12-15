module

public import KPZ.RoadUpper.Weights
public import KPZ.Turns.Sharp

@[expose] public section

namespace KPZ.RoadUpper

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad Barrier
open scoped Witness

variable {α r s t p q : ℝ} {i j n h H R : ℕ} {x y z : ℤ} {ω : Sample n} {D : Box}

variable {σ v b W : ℝ} {m : ℕ} {d w : ℤ}

theorem pad (hσ : 0 < σ) (hσ' : σ < 1) (hd : 0 < d) (hσd : 12 ≤ σ*d)
    (hv : 0 < v) (hv' : v ≤ 1) (hn : H ≤ 2*n)
    (hl : 8*(d+3:ℝ) ≤ σ*(n*v)) :
    ∃ (h m : ℕ) (w : ℤ), h+m+h = n ∧ σ/32*H ≤ (h:ℝ) ∧ 0 < m ∧ 0 < w ∧
      (1-σ)*(n*v) ≤ (d:ℝ)*w ∧ ((d:ℝ)+3)*w ≤ m*v ∧ (w:ℝ) ≤ n*v := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn' : (H:ℝ) ≤ 2*n := by exact_mod_cast hn
  let h := ⌈σ/32*H⌉₊
  let w := ⌈(1-σ)*(n*v)/d⌉
  have ht : 0 < (n:ℝ)*v := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) hl) hσ.le
  have hw : (1-σ)*(n*v) ≤ (d:ℝ)*w := by
    rw [mul_comm (d:ℝ)]
    exact (div_le_iff₀ hd').mp (Int.le_ceil _)
  have hw' : (d:ℝ)*w < (1-σ)*(n*v)+d := by
    have hs := (lt_div_iff₀ hd').mp
      (show (w:ℝ)-1 < (1-σ)*(n*v)/d by linarith only [Int.ceil_lt_add_one ((1-σ)*(n*v)/d)])
    linarith
  have hw₀ : 0 < (w:ℝ) := pos_of_mul_pos_right
    (lt_of_lt_of_le (mul_pos (sub_pos.mpr hσ') ht) hw) hd'.le
  have hsmall : (d:ℝ)*w ≤ n*v := by linarith only [hw',hl,hd']
  have h3 : 12*(w:ℝ) ≤ σ*(n*v) :=
    (mul_le_mul_of_nonneg_right hσd hw₀.le).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsmall hσ.le)
  have hh : (h:ℝ) < σ/32*H+1 := Nat.ceil_lt_add_one (by positivity)
  have hh' : (h:ℝ)*v < σ/16*(n*v)+1 := by
    linarith only [mul_lt_mul_of_pos_right hh hv,hv',
      mul_le_mul_of_nonneg_left hn' (show 0 ≤ σ*v by positivity)]
  have hm : h+h < n := by
    have he : ((h:ℝ)+h)*v < n*v := by
      linarith only [hh',hl,hd',mul_lt_mul_of_pos_right hσ' ht]
    exact_mod_cast (lt_of_mul_lt_mul_right he hv.le)
  refine ⟨h,n-(h+h),w,by omega,Nat.le_ceil _,by omega,by exact_mod_cast hw₀,hw,?_,?_⟩
  · rw [Nat.cast_sub hm.le,Nat.cast_add]
    linarith only [hh',h3,hl,hw',hd']
  linarith only [h3,mul_lt_mul_of_pos_right hσ' ht,ht]


theorem cut_shorter {q u : ℝ} (hq : 0 ≤ q) (hq' : q*speed ≤ 1)
    (hp : factor u < meanFree D n q {x} {y})
    (hr : ∀ t : ℤ, meanFree D n q {t} {y} ≤ factor 2)
    (hz : |z| ≤ |y-x|) :
    ∃ t : ℤ, |t-x| = |z| ∧ factor (u-3) < meanFree D n q {x} {t} := by
  obtain ⟨t,ht,he⟩ : ∃ t : ℤ, Intervenes x t y ∧ |t-x| = |z| := by
    rcases le_total x y with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hz
      refine ⟨x+|z|, Or.inl ⟨by linarith [abs_nonneg z],by linarith⟩,?_⟩
      simp
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hz
    refine ⟨x-|z|, Or.inr ⟨by linarith,by linarith [abs_nonneg z]⟩,?_⟩
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_abs]
  refine ⟨t,he,?_⟩
  by_contra! hc
  have hh := (meanFree_cut (t := t) (S := {x}) (U := {y}) D n hq
    (by simpa using ht)).trans (mul_le_mul' (factor_mono hq') (mul_le_mul' hc (hr t)))
  rw [← factor_add,← factor_add,show 1+(u-3+2)=u by ring] at hh
  exact hp.not_ge hh

def expense (d : ℤ) := 4 + ((12+d+mass 1)+1)*(d:ℝ)

theorem expense_pos (hd : 0 < d) : 0 < expense d := by
  have h := mass_nonneg 1
  unfold expense
  positivity

def Controlled (m : ℕ) (q W : ℝ) :=
  ∀ (D : Box) (S U : Set ℤ), Short S W →
    meanFree D m q S U ≤ factor 2 ∧ meanFree D m (2*q) S U ≤ factor 2

theorem small_cross (hc : Controlled m (1/b) W)
    (hw : 0 < w) (hw' : (w:ℝ) ≤ W) (hm : 0 < m) (hd : 0 < d)
    (hb : speed ≤ b) (hv : 0 < v) (hv' : v ≤ 1)
    (ht : ((d:ℝ)+3)*w ≤ m*v) (hl : m*loss v ≤ 2*b)
    (hx : |(x:ℝ)| ≤ d*(w:ℝ)) :
    ∃ (D : Box) (y z : ℤ), |z-y| = |x| ∧ testMass (-expense d) 2 ≤
      (law D m).real (crossing {y} {z} ((expense d+2)*b)) := by
  have hb' := speed_pos.trans_le hb
  have hz : 0 < 1/b := by positivity
  have hz' : (1/b)*speed ≤ 1 := by rw [div_mul_eq_mul_div,div_le_iff₀ hb']; simpa
  have hw₀ := (show 0 < (w:ℝ) by exact_mod_cast hw).le.trans hw'
  have hh : LocalBound m w (1/b) 2 := fun D i j => (hc D _ _ (short_cell hw' i)).1
  have hH := mass_nonneg 1
  have hf : 1/b*m*(speed-profile v) ≤ 2 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hb',one_mul]
    exact hl
  obtain ⟨D,y,z,hk,hp⟩ := Turns.sharp_crossing hh (by norm_num) hw hm hz hz' hd
    (θ := 12+d+mass 1) (by positivity) (show |v| ≤ 1 by rwa [abs_of_pos hv]) ht
    (by linarith only [hf])
  have ha : |x| ≤ |z-y| := by
    have hh : |x| ≤ d*w := by exact_mod_cast hx
    rcases hk with rfl|rfl
    · simpa using hh.trans (le_abs_self (d*w))
    simpa [show z-(z+d*w) = -(d*w) by ring] using hh.trans (le_abs_self (d*w))
  obtain ⟨t,he,ht⟩ := cut_shorter hz.le hz' hp
    (fun p => (hc D _ _ (short_singleton hw₀ p)).1) ha
  rw [show -(1+(12+(d:ℝ)+mass 1+1)*d)-3 = -expense d by unfold expense; ring] at ht
  exact ⟨D,y,t,he,large_free hz (by field_simp; linarith) ht
    (hc D _ _ (short_singleton hw₀ y)).2⟩

end
end KPZ.RoadUpper
