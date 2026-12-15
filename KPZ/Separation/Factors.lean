module

public import KPZ.Sharp.Improvement

@[expose] public section

namespace KPZ.Separation

open Filter Road
noncomputable section

variable {M Λ : ℕ} {s K L ρ : ℝ}

def Factor (s : ℝ) (M : ℕ) (Λ : ℕ) (K ρ : ℝ) :=
  ∀ n : ℕ, ∀ x β : ℝ, Admissible M n x → K ≤ n*x →
    price Λ s n x ≤ β → n*Penalty.deficit Λ x ≤ β/K →
    K*β ≤ n*Penalty.deficit Λ ((1+1/K)*x) →
    ∃ l : ℕ, 2 ≤ l ∧ (l:ℝ) ≤ K ∧ price Λ s (l*n) x ≤ ρ*β

theorem expand_deficit {x B : ℝ} (hΛ : 0 < Λ) (hK : 200 ≤ K) (hb : K ≤ B)
    (hx : 0 < x) (hx' : x ≤ 199/200) :
    Penalty.deficit Λ ((1+1/B)*x) ≤ Penalty.deficit Λ ((1+1/K)*x) := by
  have hk : 0 < K := by linarith
  have := hk.trans_le hb
  apply deficit_mono hΛ (by positivity)
    (mul_le_mul_of_nonneg_right (add_le_add_right (one_div_le_one_div_of_le hk hb) _) hx.le)
  have h : 1/K ≤ 1/200 := one_div_le_one_div_of_le (by norm_num) hK
  exact (mul_le_mul (show 1+1/K ≤ 1+1/200 by linarith) hx' hx.le
    (by norm_num)).trans (by norm_num)

theorem improve_again (hΛ : 0 < Λ) (hK : 200 ≤ K) (hL : 200 ≤ L)
    (hi : Improvement s M K Λ) (hf : Factor s M Λ L ρ) :
    Factor s M Λ (4*K*L) (ρ/4) := by
  intro n x β hx hn hp hc he
  have hk : 0 < K := by linarith
  have hl : 0 < L := by linarith
  have hk' : K ≤ 4*K*L := by nlinarith
  have hl' : L ≤ 4*K*L := by nlinarith
  have hb := (price_nonneg hΛ s n x).trans hp
  have hv (R : ℝ) (hr : 200 ≤ R) (hu : R ≤ 4*K*L) :=
    he.trans (mul_le_mul_of_nonneg_left
      (expand_deficit hΛ hr hu hx.positive hx.upper) (Nat.cast_nonneg n))
  obtain ⟨l,hl₂,hlK,hp'⟩ := hi n x β hx (hk'.trans hn) hp
    (hc.trans (div_le_div_of_nonneg_left hb hk hk'))
    ((mul_le_mul_of_nonneg_right hk' hb).trans (hv _ hK hk'))
  have hl₁ : (1:ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
  have hm : L ≤ (↑(l*n:ℕ):ℝ)*x := by
    rw [Nat.cast_mul,mul_assoc]
    exact (hl'.trans hn).trans (le_mul_of_one_le_left (by have := hx.positive; positivity) hl₁)
  have hd : (↑(l*n:ℕ):ℝ)*Penalty.deficit Λ x ≤ β/4/L := by
    rw [Nat.cast_mul,mul_assoc]
    apply (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg l)).trans
    apply (mul_le_mul_of_nonneg_right hlK (by positivity)).trans
    exact le_of_eq (by field_simp)
  have hg : L*(β/4) ≤ (↑(l*n:ℕ):ℝ)*Penalty.deficit Λ ((1+1/L)*x) := by
    rw [Nat.cast_mul,mul_assoc]
    have h := hv _ hL hl'
    apply le_trans _ (le_mul_of_one_le_left ((by positivity : 0 ≤ 4*K*L*β).trans h) hl₁)
    exact (mul_le_mul hl' (by linarith : β/4 ≤ β) (by positivity) (by positivity)).trans h
  obtain ⟨m,hm₂,hmL,hm'⟩ := hf _ _ _ (hx.mul (by omega)) hm hp' hd hg
  refine ⟨m*l,hm₂.trans (Nat.le_mul_of_pos_right _ (by omega)),?_,?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul hmL hlK (Nat.cast_nonneg _) hl.le).trans (by nlinarith)
  rw [Nat.mul_assoc]
  exact hm'.trans_eq (by ring)

theorem all_factors {N : ℕ} (hn : 0 < N) (hK : 200 ≤ K)
    (hi : ∀ Λ ≥ N, Improvement s M K Λ) (hρ : 0 < ρ) :
    ∃ L : ℝ, 200 ≤ L ∧ ∀ Λ ≥ N, Factor s M Λ L ρ := by
  have h (n : ℕ) : ∃ L : ℝ, 200 ≤ L ∧ ∀ Λ ≥ N, Factor s M Λ L ((1/4)^n) := by
    induction n with
    | zero =>
      refine ⟨K,hK,?_⟩
      intro Λ hΛ n x β hx hl hp hc he
      obtain ⟨l,hl,hk,h⟩ := hi Λ hΛ n x β hx hl hp hc he
      have hb := (price_nonneg (hn.trans_le hΛ) s n x).trans hp
      exact ⟨l,hl,hk,h.trans (by rw [pow_zero]; linarith)⟩
    | succ n ih =>
      obtain ⟨L,hL,hf⟩ := ih
      refine ⟨4*K*L,by nlinarith,fun Λ hΛ => ?_⟩
      rw [pow_succ,← div_eq_mul_one_div]
      exact improve_again (hn.trans_le hΛ) hK hL (hi Λ hΛ) (hf Λ hΛ)
  obtain ⟨n,hp⟩ := exists_pow_lt_of_lt_one hρ (by norm_num : (1:ℝ)/4 < 1)
  obtain ⟨L,hL,hf⟩ := h n
  refine ⟨L,hL,?_⟩
  intro Λ hΛ m x β hx hl hβ hc he
  obtain ⟨l,hl,hk,hb⟩ := hf Λ hΛ m x β hx hl hβ hc he
  exact ⟨l,hl,hk,hb.trans (mul_le_mul_of_nonneg_right hp.le
    ((price_nonneg (hn.trans_le hΛ) s m x).trans hβ))⟩

/-- Proposition 8.3, with one mesh and one penalty threshold for all factors. -/
theorem improvement :
    ∃ (s : ℝ) (M N : ℕ), Parameters s M ∧ 0 < N ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ K : ℝ, 200 ≤ K ∧ ∀ Λ ≥ N, Factor s M Λ K ρ := by
  obtain ⟨g,K,hK,hi⟩ := Sharp.improvement
  obtain ⟨N,h⟩ := eventually_atTop.mp (hi.and (eventually_gt_atTop 0))
  exact ⟨g.s,g.modulus,N,g.params,(h N le_rfl).2,
    fun _ => all_factors (h N le_rfl).2 hK (fun Λ hΛ => (h Λ hΛ).1)⟩

end
end KPZ.Separation
