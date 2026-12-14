module

public import KPZ.Local.Box

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

variable {Λ m : ℕ} {U : Set Point} {c : ℝ}

theorem Approx.telescope (F : ℕ → Inputs → ℝ) (hm : 0 < m)
    (h : ∀ i < m, Approx Λ U (F i-F (i+1)) c) : Approx Λ U (F 0-F m) (m*c) := by
  induction m with
  | zero => contradiction
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      simpa using h 0 (by decide)
    have hh := (ih (by omega) (fun i hi => h i (by omega))).add (h k (by omega))
    rw [Nat.cast_succ,add_mul,one_mul]
    exact hh.congr fun ω => by simp only [Pi.sub_apply,Pi.add_apply]; ring

variable {f : Frame} {F : Point → Inputs → ℝ} {a b : Point}

def lateral (a : Point) (d : ℤ) (i : ℕ) : Point := (a.1,a.2+i*d)

def forward (f : Frame) (a : Point) (i : ℕ) : Point := (a.1+i*f.layers,a.2)

theorem lateral_near {d : ℤ} (hd : |d| ≤ f.drift) (a : Point) (i : ℕ) :
    lateral a d (i+1) ∈ box f (lateral a d i) 1 := by
  simp [lateral,box,add_mul,hd]

theorem forward_near (hd : 0 ≤ f.drift) (a : Point) (i : ℕ) :
    forward f a (i+1) ∈ box f (forward f a i) 1 := by
  simp [forward,box,add_mul,hd]

theorem detour (ht : 0 < f.layers) (hd : 0 < f.drift) (hb : b ∈ box f a 1)
    (h : ∀ u v, v ∈ box f u 1 → Approx Λ (box f u 40) (F u-F v) c) :
    Approx Λ (box f a 100 \ (box f a 100 ∩ box f b 100))ᶜ (F a-F (far f a)) (600*c) := by
  let U := (box f a 100 \ (box f a 100 ∩ box f b 100))ᶜ
  let d := if a.2 ≤ b.2 then f.drift else -f.drift
  have hd' : |d| ≤ f.drift := by unfold d; split <;> simp [abs_of_pos hd]
  let p := lateral a d 200
  have hn := box_one hb
  have h₁ : Approx Λ U (F a-F p) (200*c) := by
    have he : ∀ i, box f (lateral a d i) 40 ⊆ U := by
      intro i x hx hy
      apply hy.2
      refine ⟨hy.1,?_⟩
      have ha := hy.1
      simp only [box,Set.mem_ofPred_eq,lateral,Nat.cast_ofNat,abs_le] at ha hx hn ⊢
      have hi : 0 ≤ (i:ℤ)*f.drift := by positivity
      unfold d at hx
      split at hx
      · omega
      · rw [mul_neg] at hx
        omega
    have hh := Approx.telescope (fun i => F (lateral a d i)) (by decide : 0 < 200)
      (fun i _ => (h _ _ (lateral_near hd' a i)).enlarge (he i))
    simpa [p,lateral] using hh
  have h₂ : Approx Λ U (F p-F (far f p)) (200*c) := by
    have he : ∀ i, box f (forward f p i) 40 ⊆ U := by
      intro i x hx hy
      have hu := hy.1.2
      have hv := hx.2
      simp only [forward,p,lateral,d,Nat.cast_ofNat,abs_le] at hu hv
      split at hv <;> omega
    have hh := Approx.telescope (fun i => F (forward f p i)) (by decide : 0 < 200)
      (fun i _ => (h _ _ (forward_near hd.le p i)).enlarge (he i))
    simpa [forward,far] using hh
  have h₃ : Approx Λ U (F (far f a)-F (far f p)) (200*c) := by
    have he : ∀ i, box f (lateral (far f a) d i) 40 ⊆ U := by
      intro i x hx hy
      have hu := hy.1.1
      have hv := hx.1
      simp only [lateral,far,Nat.cast_ofNat,abs_le] at hu hv
      omega
    have hh := Approx.telescope (fun i => F (lateral (far f a) d i)) (by decide : 0 < 200)
      (fun i _ => (h _ _ (lateral_near hd' (far f a) i)).enlarge (he i))
    simpa [lateral,p,far] using hh
  have hf := (h₁.add h₂).sub h₃
  rw [show 200*c+200*c+200*c = 600*c by ring] at hf
  exact hf.congr fun ω => by simp only [Pi.add_apply,Pi.sub_apply]; ring

def residual (Λ : ℕ) (f : Frame) (F : Point → Inputs → ℝ) (a : Point) (M : Inputs → ℝ) :=
  M - project Λ (box f a 100) (M - F (far f a))

theorem strip_approx {M : Inputs → ℝ} (ht : 0 < f.layers) (hd : 0 < f.drift)
    (hb : b ∈ box f a 1) (h : ∀ u v, v ∈ box f u 1 → Approx Λ (box f u 40) (F u-F v) c)
    (hm : Approx Λ (box f a 40) (M-F a) c) :
    Approx Λ (box f a 100 \ (box f a 100 ∩ box f b 100))ᶜ (M-F (far f a)) (601*c) := by
  have hu : box f a 40 ⊆ (box f a 100 \ (box f a 100 ∩ box f b 100))ᶜ := by
    intro p hp hy
    exact hy.2 ⟨hy.1,box_mono hd.le (by decide : 1+40 ≤ 100) (box_add (box_symm hb) hp)⟩
  have ha := (hm.enlarge hu).add (detour ht hd hb h)
  rw [show c+600*c = 601*c by ring] at ha
  exact ha.congr fun ω => by simp only [Pi.add_apply,Pi.sub_apply]; ring

theorem compare_near {M N : Inputs → ℝ} (ht : 0 < f.layers) (hd : 0 < f.drift)
    (hb : b ∈ box f a 1) (h : ∀ u v, v ∈ box f u 1 → Approx Λ (box f u 40) (F u-F v) c)
    (hmean : ∀ u v, (∫ ω, (F u-F v) ω ∂inputs Λ) = 0)
    (hm : Approx Λ (box f a 40) (M-F a) c) (hn : Approx Λ (box f b 40) (N-F b) c) :
    Small Λ (residual Λ f F a M - residual Λ f F b N) (2412*c) := by
  let U := box f a 100 ∩ box f b 100
  have hu : box f a 40 ⊆ U := fun _ hp => ⟨box_mono hd.le (by decide) hp,
    box_mono hd.le (by decide : 1+40 ≤ 100) (box_add (box_symm hb) hp)⟩
  have hv : box f b 40 ⊆ U := fun _ hp =>
    ⟨box_mono hd.le (by decide : 1+40 ≤ 100) (box_add hb hp),box_mono hd.le (by decide) hp⟩
  have h₁ : Approx Λ U (M-N) (c+c+c) := by
    apply (((hm.enlarge hu).add ((h a b hb).enlarge hu)).sub (hn.enlarge hv)).congr
    intro ω
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  have h₂ : Approx Λ Uᶜ (F (far f a)-F (far f b)) c :=
    (h _ _ (far_near hb)).enlarge (fun _ hp hy => far_outside ht _ hp hy.1)
  have h₃ := strip_approx ht hd hb h hm
  have h₄ := strip_approx ht hd (box_symm hb) h hn
  rw [Set.inter_comm] at h₄
  have he := projection_estimate h₁ h₂ h₃ h₄ (hmean _ _)
  rw [show 2*(c+c+c+c+601*c+601*c) = 2412*c by ring] at he
  exact he

end
end KPZ.Local
