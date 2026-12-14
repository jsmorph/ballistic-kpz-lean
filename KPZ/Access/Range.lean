module

public import KPZ.Access.Hit
public import KPZ.Panels.GridField

@[expose] public section

namespace KPZ.Access

open MeasureTheory Set Penalty Road Local Junction Filter
open scoped Classical
noncomputable section

variable {c : Setup} {J P B L N : ℕ} {ω : Inputs} {z x y : Point} {H p : ℝ}

open Activation Trials Tests

variable {t R r : ℕ} {j : ℤ} {l a b d : Marked} {ξ : Inputs}
  {u q : ℝ} {w : List Vertex} {X : ℤ → ℤ}

variable {i m n T : ℕ} {k e : ℤ}
variable {F : ℕ → ℝ} {A : ℝ}

variable {S V : Set Point} {η : Inputs} {D : Inputs → ℝ}
variable {E : Ends} {g : ℝ}
variable {Q M d₀ : ℕ} {v ε : ℝ}

def padding (R Q : ℕ) := (R+1)*Q+41

def frameBox (c : Setup) (T B R Q : ℕ) (z : Point) :=
  box c.f (c.base (anchor T B z)) (padding R Q*B)

theorem separated (c : Setup) (hb : 0 < B) (hT : B ≤ T)
    (hd : 2*padding R Q < Lattice.distance x y) :
    Disjoint (frameBox c T B R Q x) (frameBox c T B R Q y) := by
  apply c.base_disjoint
  rw [← mul_assoc]
  refine (Nat.mul_lt_mul_of_pos_right hd hb).trans_le ?_
  simp only [Lattice.distance,anchor,← sub_mul,Int.natAbs_mul,Int.natAbs_natCast,
    max_mul_of_nonneg _ _ (Nat.zero_le B)]
  exact max_le_max (Nat.mul_le_mul_left _ hT) le_rfl

theorem into_frame (h : Lattice.distance (anchor T B z) x ≤ m)
    (he : m+n ≤ padding R Q*B) :
    box c.f (c.base x) n ⊆ frameBox c T B R Q z :=
  fun _ hp => box_mono c.drift.le he (box_add (c.base_near.mpr h) hp)

theorem padding_le (hT : T ≤ Q*B) (ht : t ≤ T) :
    R*t + T + 41*B ≤ padding R Q*B := by
  have := Nat.mul_le_mul_left R (ht.trans hT)
  unfold padding
  rw [Nat.add_mul,Nat.mul_assoc,Nat.succ_mul R]
  omega

theorem attempt_frame (c : Setup) (hB : nodeRadius P ≤ B)
    (hT : T ≤ Q*B) (ht : t ≤ T) (hj : |k*(B:ℤ)| ≤ (R:ℤ)*t)
    (r : ℕ) (u : ℝ) (z : Point) :
    Uses (frameBox c T B R Q z) (attempt c P T B t R r u z k) := by
  apply (trial_uses c P r hj u _).mono
  exact into_frame (future_near _ _) (by have := padding_le (R := R) hT ht; omega)

theorem anchor_step (h : |k*(B:ℤ)| ≤ (R:ℤ)*t) (z : Point) (T : ℕ) :
    Lattice.distance (anchor T B z) (anchor T B (nextBin z k)) ≤ R*t+T := by
  simp only [distance_bounds,anchor,nextBin,Prod.fst_add,Prod.snd_add,
    add_mul,one_mul,add_sub_cancel_left,Nat.cast_add,Nat.cast_mul,Int.abs_natCast]
  have := abs_nonneg (k*(B:ℤ))
  omega

theorem event_union {U V : Set Inputs} (hu : Event S U) (hv : Event S V) :
    Event S (U ∪ V) :=
  ⟨hu.meas.union hv.meas,(hu.uses.pair hv.uses).comp (fun s => s.1 ∨ s.2)⟩

theorem failure_event (c : Setup) (hB : nodeRadius P ≤ B)
    (hT : T ≤ Q*B) (ht : t ≤ T) (hj : |k*(B:ℤ)| ≤ (R:ℤ)*t)
    (r : ℕ) (u H : ℝ) (z : Point) :
    Event (frameBox c T B R Q z) (failureAt c P T B t R r u H z k) := by
  have h := padding_le (R := R) hT ht
  have h' : Junction.radius P ≤ B := by unfold nodeRadius Junction.radius at *; omega
  apply event_union
  · apply event_union
    · exact (costly_event _ _ _ _ _).mono (box_mono c.drift.le (by omega))
    exact (costly_event _ _ _ _ _).mono (into_frame (anchor_step hj z T) (by omega))
  exact (unlikely_event c P r hj u _).mono (into_frame (future_near _ _) (by omega))

end
end KPZ.Access
