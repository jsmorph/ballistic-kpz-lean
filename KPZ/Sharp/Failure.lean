module

public import KPZ.Sharp.Params

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull

def Improves (g : Grid) :=
  ∃ K : ℝ, 200 ≤ K ∧ ∀ᶠ Λ : ℕ in atTop, Separation.Improvement g.s g.modulus K Λ

structure Failure (g : Grid) where
  K : ℝ
  Λ : ℕ
  n : ℕ
  w : ℝ
  β : ℝ
  valid : 3 ≤ Λ
  large : 200 ≤ K
  admissible : Admissible g.modulus n w
  fine : 1000000/g.s ≤ n*w
  low : price Λ g.s n w ≤ β
  cheap : n*Penalty.deficit Λ w ≤ β/K
  high : K*β ≤ n*Penalty.deficit Λ ((1+1/K)*w)
  blocked : ∀ l : ℕ, 2 ≤ l → (l:ℝ) ≤ K → β/4 < price Λ g.s (l*n) w

variable {g : Grid} {U : Ultrafilter ℕ} {P : ℕ}

theorem unbounded_failure (h : ¬ Improves g) :
    ∃ b : ℕ → Failure g, Tendsto (fun i => (b i).K) atTop atTop := by
  have h₀ (i : ℕ) : ∃ b : Failure g, (i:ℝ) ≤ b.K := by
    let K := max (i:ℝ) (max 200 (1000000/g.s))
    have hl : 200 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have hf : 1000000/g.s ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    have hn : ¬ ∀ᶠ Λ : ℕ in atTop, Separation.Improvement g.s g.modulus K Λ :=
      fun hv => h ⟨K,hl,hv⟩
    obtain ⟨Λ,hΛ,hv⟩ := ((not_eventually.mp hn).and_eventually (eventually_ge_atTop 3)).exists
    unfold Separation.Improvement at hΛ
    push Not at hΛ
    obtain ⟨n,w,β,hw,ha,hb,hc,hd,he⟩ := hΛ
    exact ⟨⟨K,Λ,n,w,β,hv,hl,hw,hf.trans ha,hb,hc,hd,he⟩,le_max_left _ _⟩
  choose b hb using h₀
  exact ⟨b,tendsto_atTop_mono hb tendsto_natCast_atTop_atTop⟩

namespace Failure

variable (b : Failure g)

theorem positive : 0 < b.Λ := by have := b.valid; omega

theorem K_pos : 0 < b.K := by linarith [b.large]

theorem enough : 1000/g.s ≤ b.n*b.w :=
  (div_le_div_of_nonneg_right (by norm_num : (1000:ℝ) ≤ 1000000) g.s_pos.le).trans b.fine

theorem budget : 0 < b.β := by
  have he := le_price b.positive g.params b.admissible b.enough
    (rule_floor b.valid g.params b.admissible b.enough)
  linarith [b.low]

theorem old_exists :
    ∃ c : Setup, c.Λ = b.Λ ∧ c.f = frame b.Λ g.s b.n b.w ∧ c.β = 2*b.β :=
  setup_exists b.positive b.admissible b.fine (by have := b.budget; positivity)
    (by linarith [b.low,b.budget])

def old := b.old_exists.choose

theorem mesh : b.old.Λ = b.Λ := b.old_exists.choose_spec.1

theorem frame_eq : b.old.f = frame b.Λ g.s b.n b.w := b.old_exists.choose_spec.2.1

theorem cost_eq : b.old.β = 2*b.β := b.old_exists.choose_spec.2.2

theorem identity : tick b.old = b.n*(1+g.s) ∧ pace b.old*g.speed = b.w :=
  at_speed b.admissible (by rw [b.mesh,b.frame_eq])

theorem interior : |pace b.old*g.speed| < (b.old.Λ:ℝ)^10 := by
  have he : (1:ℝ) ≤ (b.old.Λ:ℝ)^10 :=
    one_le_pow₀ (by exact_mod_cast b.old.valid)
  rw [b.identity.2,abs_of_pos b.admissible.positive]
  linarith [b.admissible.upper]

theorem penalty_small : penalty b.old g.speed ≤ 1/b.K := by
  rw [penalty,b.identity.1,b.identity.2,b.cost_eq,b.mesh]
  have hb := b.budget
  have := b.K_pos
  have h₁ := mul_le_mul_of_nonneg_left b.cheap
    (show 0 ≤ 1+g.s by have := g.s_pos; positivity)
  have h₂ := mul_le_mul_of_nonneg_right g.s_le hb.le
  field_simp at h₁ ⊢
  linarith only [h₁,h₂,hb]

theorem penalty_large {δ L : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/200)
    (hk : 1/δ ≤ b.K) (hL : 2*L ≤ b.K) :
    Bounds b.old ((1+δ)*g.speed) L := by
  have h₀ := b.admissible.positive
  have h₁ := b.K_pos
  have h₂ := b.budget
  have h₃ : (1+δ)*b.w ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hu h₀.le,b.admissible.upper]
  have h₄ : 1/b.K ≤ δ := (div_le_iff₀ h₁).mpr (by
    rw [div_le_iff₀ hd,mul_comm] at hk; exact hk)
  have h₅ := Separation.deficit_mono b.positive
    (show 0 ≤ (1+1/b.K)*b.w by positivity)
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl h₄) h₀.le) h₃
  have hp : pace b.old*((1+δ)*g.speed) = (1+δ)*b.w := by rw [mul_left_comm,b.identity.2]
  constructor
  · rw [hp,b.mesh,abs_of_pos (by positivity)]
    exact h₃.trans_lt (one_lt_pow₀ (by exact_mod_cast (show 1 < b.Λ by have := b.valid; omega))
      (by decide : (10:ℕ) ≠ 0))
  rw [penalty,hp,b.identity.1,b.cost_eq,b.mesh]
  have h₆ := b.high.trans (mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg b.n))
  have h₇ := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ 1+g.s by have := g.s_pos; positivity)
  field_simp
  linarith only [h₇,mul_le_mul_of_nonneg_right hL h₂.le,
    mul_nonneg g.s_pos.le (mul_nonneg h₁.le h₂.le)]

end Failure

theorem speed_limit {F : Filter ℕ} [F.NeBot] {b : ℕ → Failure g}
    (hK : Tendsto (fun i => (b i).K) F atTop)
    (x : ℝ × ℝ) (hx : x ∈ attainable F (fun i => (b i).old) P) :
    |x.1| ≤ g.speed := by
  by_contra! h
  obtain ⟨δ,hd,hδ⟩ := exists_between (show (0:ℝ) < min (1/200) (|x.1|/g.speed-1)
    by rw [lt_min_iff,sub_pos,lt_div_iff₀ g.speed_pos,one_mul]; exact ⟨by norm_num,h⟩)
  obtain ⟨hd',hd''⟩ := lt_min_iff.mp hδ
  let v := (1+δ)*g.speed
  let e := |x.1|/v-1
  have hv : 0 < v := by unfold v; have := g.speed_pos; positivity
  have he : 0 < e := by
    rw [sub_pos,lt_div_iff₀ hv,one_mul]
    unfold v
    apply (lt_div_iff₀ g.speed_pos).mp
    linarith only [hd'']
  let L := (x.2+1)/e
  have hl : 0 ≤ L := by unfold L; have := nonneg hx; positivity
  have hu : ∀ᶠ i in F, Bounds (b i).old v L := by
    filter_upwards [hK.eventually (eventually_ge_atTop (1/δ)),
      hK.eventually (eventually_ge_atTop (2*L))] with i hi hi'
    exact (b i).penalty_large hd hd'.le hi hi'
  have h₁ := coercive hv hl hu hx
  change L*max 0 e ≤ x.2 at h₁
  rw [max_eq_right he.le,show L*e = x.2+1 from div_mul_cancel₀ _ he.ne'] at h₁
  linarith

end
end KPZ.Sharp
