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

theorem record_minimum {f : ℕ → ℕ} (h : ∀ k, k₀ ≤ k →
    FirstRare b K p (2^k) (f k) ∧ f k ≤ (2^k)^3)
    {n : ℕ} (hk : k₀ ≤ k) (hn : k ≤ n)
    (hmin : ∀ i, i ∈ Finset.Icc k₀ n → 16^(n-k)*f k ≤ 16^(n-i)*f i) :
    Record b K p k₀ k (f k) ∧ n ≤ 4*k := by
  have hl := h k hk
  constructor
  · refine ⟨hk,hl.1,hl.2,fun j hj => ⟨f (k-j),(h _ (by omega)).1,?_⟩⟩
    have hh := hmin (k-j) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [show n-(k-j) = n-k+j by omega,pow_add,mul_assoc] at hh
    exact Nat.le_of_mul_le_mul_left hh (by positivity)
  · have hh := hmin n (Finset.mem_Icc.mpr ⟨hk.trans hn,le_rfl⟩)
    rw [Nat.sub_self,pow_zero,one_mul] at hh
    have hu : (16 : ℕ)^(n-k) ≤ (2^n)^3 :=
      (Nat.le_mul_of_pos_right _ hl.1.1).trans (hh.trans (h n (hk.trans hn)).2)
    rw [show (16 : ℕ) = 2^4 by decide,← pow_mul,← pow_mul] at hu
    by_contra! he
    exact (Nat.pow_lt_pow_right (by decide : (1 : ℕ) < 2)
      (show n*3 < 4*(n-k) by omega)).not_ge hu

theorem frequent_records {f : ℕ → ℕ} (h : ∀ k, k₀ ≤ k →
    FirstRare b K p (2^k) (f k) ∧ f k ≤ (2^k)^3) :
    ∃ᶠ k in atTop, Record b K p k₀ k (f k) := by
  refine frequently_atTop.mpr fun a => ?_
  let n := k₀ + 4*a
  obtain ⟨k,hk,hh⟩ := Finset.exists_min_image (Finset.Icc k₀ n)
    (fun i => 16^(n-i)*f i) ⟨n,Finset.mem_Icc.mpr ⟨by unfold n; omega,le_rfl⟩⟩
  obtain ⟨hr,hk'⟩ := record_minimum h (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hh
  exact ⟨k,by unfold n at hk'; omega,hr⟩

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
