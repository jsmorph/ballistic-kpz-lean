module

public import KPZ.Records.First

@[expose] public section

namespace KPZ.Records

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

structure Record (b K p : ℝ) (k₀ k L : ℕ) : Prop where
  start : k₀ ≤ k
  first : FirstRare b K p (2^k) L
  cubic : L ≤ (2^k)^3
  prior : ∀ j, j ≤ k-k₀ → ∃ l, FirstRare b K p (2^(k-j)) l ∧ L ≤ 16^j*l

variable {b K p : ℝ} {k₀ k L : ℕ}

theorem frequent_minima {f : ℕ → ℕ}
    (h : ∀ k, k₀ ≤ k → 1 ≤ f k ∧ f k ≤ (2^k)^3) :
    ∃ᶠ k in atTop, k₀ ≤ k ∧ ∀ j, j ≤ k-k₀ → f k ≤ 16^j*f (k-j) := by
  refine frequently_atTop.mpr fun a => ?_
  let n := k₀ + 4*a
  obtain ⟨k,hk,hh⟩ := Finset.exists_min_image (Finset.Icc k₀ n)
    (fun i => 16^(n-i)*f i) ⟨n,Finset.mem_Icc.mpr ⟨by unfold n; omega,le_rfl⟩⟩
  obtain ⟨hk,hn⟩ := Finset.mem_Icc.mp hk
  have h₀ := hh n (Finset.mem_Icc.mpr ⟨hk.trans hn,le_rfl⟩)
  rw [Nat.sub_self,pow_zero,one_mul] at h₀
  have hu : (16:ℕ)^(n-k) ≤ (2^n)^3 :=
    (Nat.le_mul_of_pos_right _ (h k hk).1).trans (h₀.trans (h n (hk.trans hn)).2)
  rw [show (16:ℕ) = 2^4 by decide,← pow_mul,← pow_mul] at hu
  have h₁ : n ≤ 4*k := by
    by_contra! he
    exact (Nat.pow_lt_pow_right (by decide : (1:ℕ) < 2)
      (show n*3 < 4*(n-k) by omega)).not_ge hu
  refine ⟨k,by unfold n at h₁; omega,hk,?_⟩
  intro j hj
  have hx := hh (k-j) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  rw [show n-(k-j) = n-k+j by omega,pow_add,mul_assoc] at hx
  exact Nat.le_of_mul_le_mul_left hx (by positivity)

theorem frequent_records {f : ℕ → ℕ} (h : ∀ k, k₀ ≤ k →
    FirstRare b K p (2^k) (f k) ∧ f k ≤ (2^k)^3) :
    ∃ᶠ k in atTop, Record b K p k₀ k (f k) := by
  refine (frequent_minima (k₀ := k₀) (f := f)
    (fun k hk => ⟨(h k hk).1.1,(h k hk).2⟩)).mono ?_
  rintro k ⟨hk,hh⟩
  exact ⟨hk,(h k hk).1,(h k hk).2,fun j hj => ⟨_,(h (k-j) (by omega)).1,hh j hj⟩⟩

theorem exists_records (hb : |b| < 1) (hK : 100 ≤ K) (hp : 0 < p)
    (hf : FastStrip b (slopePlus b)) :
    ∃ k₀, ∃ᶠ k : ℕ in atTop, ∃ L, Record b K p k₀ k L := by
  obtain ⟨k₀,f,hf⟩ := lengths hb hK hp hf
  exact ⟨k₀,(frequent_records hf).mono fun k h => ⟨f k,h⟩⟩

theorem Record.subcritical (h : Record b K p k₀ k L) {j n : ℕ} (hj : j ≤ k-k₀)
    (hn : 1 ≤ n) (hlt : 16^j*n < L) :
    p < crossingChance b K (2^(k-j)) n := by
  obtain ⟨l,hl,he⟩ := h.prior j hj
  exact hl.2.2 n hn (lt_of_not_ge fun hle => hlt.not_ge
    (he.trans (Nat.mul_le_mul_left _ hle)))

end
end KPZ.Records
