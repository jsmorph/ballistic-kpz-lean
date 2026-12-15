module

public import KPZ.Jump.Move.Visible

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

variable {P Q₀ : FieldLaw} {g₀ : ℝ}

def positions (M g : ℝ) := Icc (-M-7*g) (M+7*g)

def outside (M g z : ℝ) := Icc (-M) M ∩ {x | x ≤ z-3*g ∨ z+5*g ≤ x}

def padded (M g z : ℝ) := Icc (-M-1) (z-3*g) ∪ Icc (z+5*g) (M+1)

theorem outside_subset (M g z : ℝ) : outside M g z ⊆ padded M g z := by
  rintro x ⟨⟨ha,hb⟩,hx|hx⟩
  · exact Or.inl ⟨by linarith,hx⟩
  exact Or.inr ⟨hx,by linarith⟩

abbrev base (σ : LineLaw) (P : FieldLaw) (τ : Time) (M : ℝ) :=
  source σ P τ (-M-2)

abbrev Frame (σ : LineLaw) (P Q : FieldLaw) (τ : Time) (M g ε z : ℝ) :=
  Interpolation (base σ P τ M) (base σ Q τ M) (cut (-M-2) z (z+g) (M+2)) ε

structure Ready (σ : LineLaw) (P Q : FieldLaw) (τ : Time) (M g d ε : ℝ) : Prop where
  radius : 1 ≤ M
  gap : 0 < g
  narrow : g ≤ 1/20
  width : 0 < d
  ratio : 2*d ≤ g
  error : 0 ≤ ε
  brownian : Brownian.Law σ 2
  adjoint : Flat.Adjoint σ Q
  forward : FreshBound σ P τ d (2*M+4) ε
  reverse : FreshBound σ Q τ d (2*M+4) ε
  frame : ∀ z ∈ positions M g, Nonempty (Frame σ P Q τ M g ε z)

theorem Ready.small (h : Ready σ P Q₀ τ M g₀ d ε) : g₀ ≤ 1/10 :=
  h.narrow.trans (by norm_num)

theorem ready_poly (h : Normalized σ P) (h' : Normalized σ Q₀)
    (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q₀)
    (ha : Flat.Adjoint σ Q₀) (L N : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ τ : Time, AtScale t τ → ∀ M : ℝ, 1 ≤ M → 2*M+4 ≤ t^L →
      Ready σ P Q₀ τ M (buffer t) (short t) (1/t^N) := by
  filter_upwards [fresh_bound h hs L N,fresh_bound h' hs' L N,cut_rate h h' hs hs' L N,
    eventually_ge_atTop (20:ℝ)] with t h₁ h₂ h₃ ht τ hτ M hM he
  have ht' : 2 ≤ t := by linarith
  have ht₀ : 0 < t := by linarith
  have hg := buffer_pos ht₀
  have hg' : buffer t ≤ 1/20 := one_div_le_one_div_of_le (by norm_num)
    (ht.trans (le_self_pow₀ (by linarith) (by decide)))
  refine ⟨hM,hg,hg',short_pos ht₀,buffer_short ht',by positivity,h.brownian,ha,
    (fun a b c e ha hb hc he' => h₁ τ hτ a b c e ha hb (hc.trans he) (he'.trans he)),
    (fun a b c e ha hb hc he' => h₂ τ hτ a b c e ha hb (hc.trans he) (he'.trans he)),?_⟩
  rintro z ⟨hl,hr⟩
  apply Interpolation.exists_of_near (measurable_cut _ _ _ _)
  exact h₃ τ hτ _ _ _ _ (by linarith only [hl,hg']) (by ring) (by linarith only [hr,hg'])
    (by linarith only [hl,he,hg'])

theorem ready (h : Normalized σ P) (h' : Normalized σ Q₀)
    (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q₀)
    (ha : Flat.Adjoint σ Q₀) (N : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ τ : Time, AtScale t τ → ∀ M : ℝ, 1 ≤ M → M ≤ t →
      Ready σ P Q₀ τ M (buffer t) (short t) (1/t^N) := by
  filter_upwards [ready_poly h h' hs hs' ha 2 N,eventually_ge_atTop (10:ℝ)]
    with t hr ht τ hτ M hM hM'
  exact hr τ hτ M hM (by nlinarith)

namespace Ready

theorem forward_mean (h : Ready σ P Q₀ τ M g₀ d ε) (hz : z ∈ positions M g₀)
    (hx : x ∈ Icc z (z+g₀)) (Γ : Frame σ P Q₀ τ M g₀ ε x)
    {φ : Views → ℝ} (hφ : Test 1 φ) :
    |(∫ w, φ (outputView (-M-1) (z-3*g₀) (z+5*g₀) (M+1) w) ∂Γ.law) -
      ∫ w, ∫ F, φ (w.1,newLeft τ d (-M-1) (z-3*g₀) (w,F),portion (z+5*g₀) (M+1) w.2)
        ∂(P : Measure Passage) ∂base σ Q₀ τ M| ≤ ε+ε := by
  have h₁ := h.gap
  have h₂ := h.narrow
  have h₃ := h.width
  have h₄ := h.ratio
  obtain ⟨hl,hr⟩ := hz
  obtain ⟨ha,hb⟩ := hx
  have hf := h.forward (-M-1) (z-3*g₀) (x+g₀) (M+2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by
      apply Set.disjoint_left.mpr
      rintro y ⟨_,hy⟩ ⟨hy',_⟩
      linarith)
  exact Γ.retain_input (hf.left (by linarith) (by linarith) (by linarith))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hφ

theorem reverse_mean (h : Ready σ P Q₀ τ M g₀ d ε) (hz : z ∈ positions M g₀)
    (hx : x ∈ Icc z (z+g₀)) (Γ : Frame σ P Q₀ τ M g₀ ε x)
    {φ : Views → ℝ} (hφ : Test 1 φ) :
    |(∫ w, φ (inputView (-M-1) (z-3*g₀) (z+5*g₀) (M+1) w) ∂Γ.law) -
      ∫ w, ∫ F, φ (w.2,portion (-M-1) (z-3*g₀) w.1,newRight τ d (z+5*g₀) (M+1) (w,F))
        ∂(Q₀ : Measure Passage) ∂base σ P τ M| ≤ ε+(ε+ε) := by
  have h₁ := h.gap
  have h₂ := h.narrow
  have h₃ := h.width
  have h₄ := h.ratio
  obtain ⟨hl,hr⟩ := hz
  obtain ⟨ha,hb⟩ := hx
  have hf := h.reverse (z+5*g₀) (M+1) (-M-2) x
    (by linarith) (by linarith) (by linarith) (by linarith) (by
      apply Set.disjoint_left.mpr
      rintro y ⟨hy,_⟩ ⟨_,hy'⟩
      linarith)
  exact Γ.retain_output (hf.right h.brownian h.adjoint (by linarith) (by linarith)
    (by linarith) (by linarith)) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hφ

end Ready

end
end KPZ.Jump
