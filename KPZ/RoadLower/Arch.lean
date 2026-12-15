module

public import KPZ.RoadLower.Supply

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Penalty Road Barrier

variable {h l : ℤ} {Z : Environment} {X : ℤ → ℤ} {B : Block n}

variable {θ C : ℝ} {d e l₀ : ℤ}
open scoped Classical

open ProbabilityTheory
variable {ω η : Inputs}

variable {S U : Finset Point} {A B' : Set Inputs}

variable {Y : ℤ → ℤ}


variable {K L M : ℝ}

variable {J t₀ : ℕ} {ρ A W E : ℝ}

def Arch (Λ : ℕ) (D : Box) (h : ℤ) (n : ℕ) (z : ℤ) (W E : ℝ) : Set Inputs :=
  {ω | ∃ (m r : ℕ) (x y : ℤ) (b c d : ℝ),
    n=m+r+m ∧ (x:ℝ) ≤ z-W ∧ (z:ℝ)+W ≤ y ∧ 2*b+c ≤ -E ∧
    ω ∈ BoundedLeg Λ D h m x y b b ∧
    ω ∈ BoundedLeg Λ D (h+m) r y y c d ∧
    ω ∈ BoundedLeg Λ D (h+m+r) m y x b b}

theorem strip_subset {E : Box} (hs : D ⊆ E) (hl : l ≤ h) (hr : h+m ≤ l+n) :
    strip D h m ⊆ strip E l n := by
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := strip_mem.mp hp
  exact strip_mem.mpr ⟨hl.trans h₁,h₂.trans_le hr,hs h₃⟩

theorem arch_rises (Λ : ℕ) (D : Box) (h : ℤ) (n : ℕ) (z : ℤ) (W E : ℝ) :
    Rises (strip D h n) (Arch Λ D h n z W E) := by
  rintro ω η he ⟨m,r,x,y,b,c,d,rfl,hx,hy,hb,h₁,h₂,h₃⟩
  refine ⟨m,r,x,y,b,c,d,rfl,hx,hy,hb,?_,?_,?_⟩
  · exact (leg_rises _ _ _ _ _ _ _ _).enlarge
      (strip_subset (Finset.Subset.refl _) le_rfl (by omega)) ω η he h₁
  · exact (leg_rises _ _ _ _ _ _ _ _).enlarge
      (strip_subset (Finset.Subset.refl _) (by omega) (by omega)) ω η he h₂
  exact (leg_rises _ _ _ _ _ _ _ _).enlarge
    (strip_subset (Finset.Subset.refl _) (by omega) (by omega)) ω η he h₃

theorem arch_prob (hn : n=m+r+m) (hx : (x:ℝ) ≤ z-W) (hy : (z:ℝ)+W ≤ y)
    (hb : 2*b+c ≤ -E) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h₁ : p ≤ (inputs Λ).real (BoundedLeg Λ D h m x y b b))
    (h₂ : q ≤ (inputs Λ).real (BoundedLeg Λ D (h+m) r y y c s))
    (h₃ : p ≤ (inputs Λ).real (BoundedLeg Λ D (h+m+r) m y x b b)) :
    p*q*p ≤ (inputs Λ).real (Arch Λ D h n z W E) := by
  have hu := leg_rises Λ D h m x y b b
  have hv := leg_rises Λ D (h+m) r y y c s
  have hw := leg_rises Λ D (h+m+r) m y x b b
  have h₄ := (hu.inter hv).independent hw
    (Finset.disjoint_union_left.mpr ⟨strip_disjoint (by omega),strip_disjoint le_rfl⟩) Λ
  rw [hu.independent hv (strip_disjoint le_rfl)] at h₄
  refine (mul_le_mul (mul_le_mul h₁ h₂ hq measureReal_nonneg) h₃ hp
    (by apply mul_nonneg <;> exact measureReal_nonneg)).trans ?_
  rw [← h₄]
  exact measureReal_mono (fun _ hω =>
    ⟨m,r,x,y,b,c,s,hn,hx,hy,hb,hω.1.1,hω.1.2,hω.2⟩) (measure_ne_top _ _)

theorem small_window (hx : |(x:ℝ)-z|+r ≤ R) : KPZ.window x r ⊆ KPZ.window z R := by
  intro i hi
  have h₁ : |(i:ℝ)-x| ≤ r := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (mem_window.mp hi)
  apply mem_window.mpr
  apply (Nat.cast_le (α := ℝ)).mp
  have h₂ : |(i:ℝ)-z| ≤ R := by
    linarith only [h₁,hx,abs_sub_le (i:ℝ) x z]
  simpa using h₂

theorem traverse (hs : Supply α ρ L M p i J Λ) (hp : 0 ≤ p) (hM : 0 ≤ M)
    (hv : |(d:ℝ)| ≤ ρ*Dyad.radius α i) (he : x+n*d = y)
    (hx : |(x:ℝ)-z|+↑⌈L*Dyad.radius α i⌉₊ ≤ R)
    (hy : |(y:ℝ)-z|+↑⌈L*Dyad.radius α i⌉₊ ≤ R) (h : ℤ) :
    p^n ≤ (inputs Λ).real (BoundedLeg Λ (KPZ.window z R) h (n*layersAt i Λ) x y
      (n*(M*amplitude α i)) (n*(M*amplitude α i))) := by
  let f (j : ℕ) := x+j*d
  have hf (j : ℕ) (hj : j < n) : |(f j:ℝ)-z|+↑⌈L*Dyad.radius α i⌉₊ ≤ R := by
    have h₁ := abs_le.mp (le_sub_iff_add_le.mpr hx)
    have h₂ := abs_le.mp (le_sub_iff_add_le.mpr hy)
    have h₃ : (f j:ℝ) = x+j*(d:ℝ) := by simp [f]
    have h₄ : (y:ℝ) = x+n*(d:ℝ) := by rw [← he]; push_cast; rfl
    rw [← le_sub_iff_add_le,abs_le]
    have h₅ : (j:ℝ) ≤ n := Nat.cast_le.mpr hj.le
    rcases le_total 0 (d:ℝ) with h₆|h₆
    · constructor <;> linarith only [h₁,h₂,h₃,h₄,mul_nonneg (Nat.cast_nonneg j) h₆,
        mul_le_mul_of_nonneg_right h₅ h₆]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg j) h₆,mul_le_mul_of_nonpos_right h₅ h₆]
  have hq : 0 ≤ M*amplitude α i := mul_nonneg hM (amplitude_pos _ _).le
  have hh : f 0 = x := by simp [f]
  have hh' : f n = y := he
  rw [← hh,← hh']
  apply repeat_prob hp hq h f
  intro j hj
  apply hs.arm _ _ _ _ (small_window (hf j hj))
  have : (f (j+1):ℝ) - f j = (d:ℝ) := by unfold f; push_cast; ring
  rwa [this]

theorem arch_units (hs : Supply α ρ L M p i J Λ) (hp : 0 ≤ p) (hM : 0 ≤ M)
    (hn : n = (m*layersAt i Λ)+(r*layersAt (i+J) Λ)+(m*layersAt i Λ))
    (hv : 2*|(d:ℝ)| ≤ ρ*Dyad.radius α i)
    (hw : W ≤ m*(d:ℝ)) (hd : (0:ℤ) ≤ d)
    (hr : m*(d:ℝ)+↑⌈L*Dyad.radius α i⌉₊ ≤ R)
    (he : 2*m*(M*amplitude α i)+r*(-amplitude α i/2) ≤ -E) (h z : ℤ) :
    p^m*p^r*p^m ≤ (inputs Λ).real (Arch Λ (KPZ.window z R) h n z W E) := by
  let x := z-m*d
  let y := z+m*d
  have hx : (x:ℝ) = z-m*(d:ℝ) := by simp [x]
  have hy : (y:ℝ) = z+m*(d:ℝ) := by simp [y]
  have hx' : |(x:ℝ)-z|+↑⌈L*Dyad.radius α i⌉₊ ≤ R := by
    rw [hx,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    exact hr
  have hy' : |(y:ℝ)-z|+↑⌈L*Dyad.radius α i⌉₊ ≤ R := by
    rw [hy,add_sub_cancel_left,abs_of_nonneg (by positivity)]
    exact hr
  let l := h+↑(m*layersAt i Λ:ℕ)
  have h₁ := traverse (n := m) hs hp hM
    (by simpa [abs_mul] using hv : |((2*d:ℤ):ℝ)| ≤ ρ*Dyad.radius α i)
    (by unfold x y; ring) hx' hy' h
  have h₂ := repeat_prob (n := r) (m := layersAt (i+J) Λ) hp
    (mul_nonneg hM (amplitude_pos α i).le) l (fun _ => y)
    (fun _ _ => hs.saving _ y _ (small_window hy'))
  have h₃ := traverse (n := m) hs hp hM
    (by simpa [abs_mul] using hv : |((-2*d:ℤ):ℝ)| ≤ ρ*Dyad.radius α i)
    (by unfold x y; ring) hy' hx' (l+↑(r*layersAt (i+J) Λ:ℕ))
  exact arch_prob hn (by linarith only [hx,hw]) (by linarith only [hy,hw])
    (by linarith only [he]) (by positivity) (by positivity) h₁ h₂ h₃

end
end KPZ.RoadLower
