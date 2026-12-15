module

public import KPZ.RoadLower.Arch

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

theorem layers_add (i j Λ : ℕ) :
    layersAt (i+j) Λ = 2^j * layersAt i Λ := by
  unfold layersAt Dyad.duration
  rw [pow_add]
  ring

theorem layers_split (he : 2^t₀ = m+r*2^J+m) (i Λ : ℕ) :
    layersAt (i+t₀) Λ = m*layersAt i Λ+r*layersAt (i+J) Λ+m*layersAt i Λ := by
  rw [layers_add,layers_add,he]
  ring

theorem arch_sizes (hM : 1 ≤ M) (J : ℕ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ᶠ t : ℕ in atTop, ∃ m r : ℕ,
      2^t = m+r*2^J+m ∧ G*m = 2^t ∧ 8*(m:ℝ)*M ≤ r ∧
      (2:ℝ)^t ≤ 2*r*2^J := by
  obtain ⟨g,hg⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (8*M*2^J+2)) |>.exists
  have h₁ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := J)
  have h₂ : (4:ℝ) ≤ 2^g := by linarith only [hg,one_le_mul_of_one_le_of_one_le hM h₁]
  have h₃ : 2 ≤ (2:ℕ)^g := by exact_mod_cast (by linarith : (2:ℝ) ≤ 2^g)
  refine ⟨2^g,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop (g+J)] with t ht
  let H : ℕ := 2^(t-(g+J))
  have he : 2^t = H*2^g*2^J := by unfold H; rw [← pow_add,← pow_add]; congr 1; omega
  refine ⟨H*2^J,H*(2^g-2),?_,?_,?_,?_⟩
  · rw [he]
    have hh := congrArg (fun v : ℕ => H*v*2^J) (Nat.sub_add_cancel h₃)
    linarith only [hh]
  · have hh := congrArg (Nat.cast : ℕ → ℝ) he
    push_cast at hh ⊢
    linarith only [hh]
  · rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h₃]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) H)]
  have hh := congrArg (Nat.cast : ℕ → ℝ) he
  rw [Nat.cast_mul,Nat.cast_sub h₃]
  push_cast at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ H*2^J)]

theorem units_cost (ha : 0 < A) (h₁ : 8*(m:ℝ)*M ≤ r) (h₂ : (2:ℝ)^t₀ ≤ 2*r*2^J) :
    2*m*(M*A)+r*(-A/2) ≤ -(1/(8*2^J)*2^t₀*A) := by
  have hh : 1/(8*2^J)*2^t₀ ≤ (r:ℝ)/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h₂]
  linarith only [mul_le_mul_of_nonneg_right h₁ ha.le,mul_le_mul_of_nonneg_right hh ha.le]

theorem units_offset (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hW : 4/ρ ≤ W)
    (hL : 1 ≤ L) (hG : 1 ≤ C) (ht : C*m=2^t₀) :
    ∃ d : ℤ, 0 ≤ d ∧ 2*|(d:ℝ)| ≤ ρ*W ∧ ρ/(4*C)*2^t₀*W ≤ m*(d:ℝ) ∧
      m*(d:ℝ)+↑⌈L*W⌉₊ ≤ (⌈(L+2)*2^t₀*W⌉₊:ℝ) := by
  have hw : 0 < W := lt_of_lt_of_le (by positivity) hW
  have hc : 0 < C := zero_lt_one.trans_le hG
  let d := ⌊ρ*W/2⌋
  have hd : (0:ℤ) ≤ d := Int.floor_nonneg.mpr (by positivity)
  have h₁ : (d:ℝ) ≤ ρ*W/2 := Int.floor_le _
  have h₂ : ρ*W/4 ≤ (d:ℝ) := by
    linarith only [Int.lt_floor_add_one (ρ*W/2),(div_le_iff₀ hρ).mp hW]
  refine ⟨d,hd,?_,?_,?_⟩
  · rw [abs_of_nonneg (by positivity)]
    linarith only [h₁]
  · rw [← ht]
    calc
      _ = m*(ρ*W/4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)
  apply le_trans _ (Nat.le_ceil _)
  have h₃ : (d:ℝ) ≤ W := by linarith only [h₁,hw,mul_le_of_le_one_left hw.le hρ']
  have h₄ : (m:ℝ) ≤ 2^t₀ := ht ▸ le_mul_of_one_le_left (Nat.cast_nonneg _) hG
  have h₅ : 1 ≤ W := by linarith only [(div_le_iff₀ hρ).mp hW,mul_le_of_le_one_left hw.le hρ']
  have h₆ : (L+1)*W ≤ (L+1)*W*2^t₀ :=
    le_mul_of_one_le_right (by have := zero_le_one.trans hL; positivity)
      (one_le_pow₀ (by norm_num))
  linarith only [h₅,h₆,mul_le_mul h₄ h₃ (by positivity : (0:ℝ) ≤ d) (by positivity),
    Nat.ceil_lt_add_one (by have := zero_le_one.trans hL; positivity : (0:ℝ) ≤ L*W)]

def ArchChance (Λ m R : ℕ) (W E p : ℝ) :=
  ∀ h z : ℤ, p ≤ (inputs Λ).real (Arch Λ (KPZ.window z R) h m z W E)

theorem arch_panels (A : Setup α) :
    ∃ D κ δ : ℝ, 1 ≤ D ∧ 0 < κ ∧ κ ≤ 1 ∧ 0 < δ ∧
      ∀ᶠ t : ℕ in atTop, ∃ q : ℝ, 0 < q ∧ ∀ᶠ i : ℕ in atTop, Touch α i →
        ∀ Λ, Fine (i+t) Λ → ArchChance Λ (layersAt (i+t) Λ) ⌈D*2^t*Dyad.radius α i⌉₊
        (κ*2^t*Dyad.radius α i) (δ*2^t*amplitude α i) q := by
  obtain ⟨J,L,M,p,hL,hM,hp,hs⟩ := supply A
  obtain ⟨G,hG,ht⟩ := arch_sizes hM J
  have hρ := A.rho
  have hg := zero_lt_one.trans_le hG
  refine ⟨L+2,A.ρ/(4*G),1/(8*2^J),by linarith,by positivity,
    (div_le_one (by positivity)).mpr (by linarith [A.rho_le]),by positivity,?_⟩
  filter_upwards [ht,eventually_ge_atTop J] with t ht ht'
  obtain ⟨m,r,h₁,h₂,h₃,h₄⟩ := ht
  refine ⟨p^m*p^r*p^m,by positivity,?_⟩
  filter_upwards [hs,(radius_large A.alpha A.half).eventually_ge_atTop (4/A.ρ)] with
    i hs hi hc Λ hΛ h z
  obtain ⟨d,hd,hv,hw,hr⟩ := units_offset hρ A.rho_le hi hL hG h₂
  exact arch_units (hs hc Λ (hΛ.mono (by omega))) hp.le (zero_le_one.trans hM)
    (layers_split h₁ i Λ) hv hw hd hr (units_cost (amplitude_pos _ _) h₃ h₄) h z

end
end KPZ.RoadLower
