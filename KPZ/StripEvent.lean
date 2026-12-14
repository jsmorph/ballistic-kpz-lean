module

public import KPZ.Strip
public import KPZ.Profile

@[expose] public section

namespace KPZ

noncomputable section

def Cross (c d R : ℝ) (rs : List History) (x y : ℤ) (k : ℕ) : Prop :=
  x ∈ band c R ∧ y ∈ band (c+d*rs.length) R ∧ Leg (tube c d R rs) x y k

def RareTest (b K s : ℝ) (rs : List History) : Prop :=
  ∃ x y k, Cross 0 b (8*s) rs x y k ∧ profile b * rs.length - K*s < k

def Fast (c d R p u : ℝ) (rs : List History) : Prop :=
  ∃ x y k, Cross c d R rs x y k ∧ u < k + p*((y : ℝ) - x)

def RareAt (c b K s : ℝ) (rs : List History) : Prop :=
  ∃ x y k, Cross c b (8*s) rs x y k ∧ profile b * rs.length - K*s < k

def FreeFast (c b R m u : ℝ) (rs : List History) : Prop :=
  ∃ pre mid post, rs = pre ++ mid ++ post ∧
    Fast (c+b*pre.length) b R (-m) ((profile b - m*b)*mid.length + u) mid

theorem Cross.widen {c d R a b S : ℝ} {rs : List History} {x y : ℤ} {k : ℕ}
    (h : Cross c d R rs x y k)
    (hs : ∀ i : ℕ, i ≤ rs.length → |(c+d*i)-(a+b*i)| + R ≤ S) :
    Cross a b S rs x y k := by
  exact ⟨band_subset (by simpa using hs 0 (by simp)) h.1,
    band_subset (hs _ le_rfl) h.2.1,
    h.2.2.mono (tube_mono _ fun i hi => hs i hi.le)⟩

theorem Cross.append {c d R : ℝ} {rs us : List History} {x y z : ℤ} {k l : ℕ}
    (h : Cross c d R rs x y k) (g : Cross (c+d*rs.length) d R us y z l) :
    Cross c d R (rs ++ us) x z (k+l) := by
  refine ⟨h.1,?_,?_⟩
  · rw [List.length_append, Nat.cast_add, mul_add, ← add_assoc]
    exact g.2.1
  · rw [tube_append]
    exact h.2.2.append g.2.2

end
end KPZ
