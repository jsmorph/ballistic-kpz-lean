module

public import KPZ.Intervals.Variational

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Equilibrium

variable {π : ProbabilityMeasure Profile} {a b c : ℝ} {x y z : ℤ}

theorem reverse_cut (hπ : StationarySlopes π) (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ᵐ ξ ∂joint hπ, reverse (noise ξ (a,c)) =
      join (reverse (noise ξ (b,c)),reverse (noise ξ (a,b))) := by
  filter_upwards [(noise_law hπ).quasiMeasurePreserving.ae (concat hab hbc)] with ξ h
  rw [h,reverse_join]

theorem K_concat (hπ : StationarySlopes π) (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ᵐ ξ ∂joint hπ, ∀ x y z k l, K a b x y ξ = ↑(k : ℕ) → K b c y z ξ = ↑(l : ℕ) →
      ∃ m : ℕ, K a c x z ξ = ↑m ∧ k+l ≤ m := by
  filter_upwards [reverse_cut hπ hab hbc,noise_regular hπ a b,noise_regular hπ b c,
    noise_regular hπ a c] with ξ he h1 h2 h3
  intro x y z k l hk hl
  have hd := h3.2 z
  unfold K
  rw [he] at hd ⊢
  obtain ⟨m,hm,hlm⟩ := passage_join h2.1 h1.1 hd hl hk
  exact ⟨m,hm,by rwa [add_comm]⟩

theorem K_split (hπ : StationarySlopes π) (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ᵐ ξ ∂joint hπ, ∀ x z m, K a c x z ξ = ↑(m : ℕ) →
      ∃ y k l, K a b x y ξ = ↑(k : ℕ) ∧ K b c y z ξ = ↑(l : ℕ) ∧ m = k+l := by
  filter_upwards [reverse_cut hπ hab hbc,noise_regular hπ a b,noise_regular hπ b c,
    noise_regular hπ a c] with ξ he h1 h2 h3
  intro x z m hm
  have hd := h3.2 z
  unfold K at hm
  rw [he] at hd hm
  obtain ⟨y,l,k,hl,hk,hlk⟩ := passage_split h2.2 h1.2 h2.1 h1.1 hd hm
  exact ⟨y,k,l,hk,hl,by rwa [add_comm]⟩

theorem Maximizes.eq {ξ : Trajectory} {k : ℕ} (h : Maximizes a b x y ξ)
    (hk : K a b x y ξ = ↑k) : H b y ξ = H a x ξ + k - speed*(b-a) := by
  obtain ⟨l,hl,he⟩ := h
  rwa [show k = l from WithBot.coe_eq_coe.mp (hk.symm.trans hl)]

theorem maximizing_through (hπ : StationarySlopes π) (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ᵐ ξ ∂joint hπ, ∀ x y z k l, K a b x y ξ = ↑(k : ℕ) → K b c y z ξ = ↑(l : ℕ) →
      (Maximizes a b x y ξ ∧ Maximizes b c y z ξ ↔
        Maximizes a c x z ξ ∧ K a c x z ξ = ↑(k+l)) := by
  filter_upwards [K_concat hπ hab hbc,H_offer hπ hab,H_offer hπ hbc,
    H_offer hπ (hab.trans hbc)] with ξ hcat h1 h2 h3
  intro x y z k l hk hl
  have ht : speed*(c-a) = speed*(b-a) + speed*(c-b) := by ring
  constructor
  · rintro ⟨hx,hy⟩
    have he : H c z ξ = H a x ξ + ((k+l : ℕ) : ℝ) - speed*(c-a) := by
      rw [hy.eq hl,hx.eq hk,ht,Nat.cast_add]
      ring
    obtain ⟨m,hm,hge⟩ := hcat x y z k l hk hl
    have hle : (m : ℝ) ≤ ((k+l : ℕ) : ℝ) := by linarith [h3 _ _ _ hm]
    have he' : m = k+l := le_antisymm (by exact_mod_cast hle) hge
    subst m
    exact ⟨⟨_,hm,he⟩,hm⟩
  · rintro ⟨hx,he⟩
    have h := hx.eq he
    rw [Nat.cast_add,ht] at h
    have hl1 := h1 _ _ _ hk
    have hl2 := h2 _ _ _ hl
    exact ⟨⟨_,hk,by linarith⟩,⟨_,hl,by linarith⟩⟩

theorem maximizing_split (hπ : StationarySlopes π) (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ᵐ ξ ∂joint hπ, ∀ x z, Maximizes a c x z ξ ↔
      ∃ y, Maximizes a b x y ξ ∧ Maximizes b c y z ξ := by
  filter_upwards [K_split hπ hab hbc,maximizing_through hπ hab hbc] with ξ hsplit h
  intro x z
  constructor
  · intro hx
    obtain ⟨m,hm,he⟩ := hx
    obtain ⟨y,k,l,hk,hl,rfl⟩ := hsplit _ _ _ hm
    exact ⟨y,(h _ _ _ _ _ hk hl).mpr ⟨⟨_,hm,he⟩,hm⟩⟩
  · rintro ⟨y,⟨k,hk,he⟩,⟨l,hl,hf⟩⟩
    exact ((h _ _ _ _ _ hk hl).mp ⟨⟨_,hk,he⟩,⟨_,hl,hf⟩⟩).1

theorem maximizing_extend (hπ : StationarySlopes π) (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ᵐ ξ ∂joint hπ, ∀ y z, Maximizes b c y z ξ →
      ∃ x, Maximizes a b x y ξ ∧ Maximizes a c x z ξ := by
  filter_upwards [maximizing_exists hπ hab,maximizing_split hπ hab hbc] with ξ h hsplit
  intro y z hy
  obtain ⟨x,hx⟩ := h y
  exact ⟨x,hx,(hsplit x z).mpr ⟨y,hx,hy⟩⟩

end
end KPZ.Intervals
