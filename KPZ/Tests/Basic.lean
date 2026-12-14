module

public import KPZ.Junction.Budget
public import KPZ.Junction.SavingTail

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction
open scoped Classical

def finish (T : ℕ) (j : ℤ) : Point := (T,j)

def Feasible (c : Setup) (P T R : ℕ) (ω : Inputs) (j : ℤ) (q : ℝ) : Prop :=
  |j| ≤ (R:ℤ)*T ∧ ∃ p, c.Follows ω (c.junction P 0 ω) (c.junction P (finish T j) ω) q p ∧
    ∀ u ∈ c.node P 0 ω::p, u ∈ c.square 0 (R*T)

def Allowed (c : Setup) (P T R : ℕ) (S : Set ℤ) : Prop :=
  ∀ ω, ∃ j ∈ S, ∃ q, Feasible c P T R ω j q

def scores (c : Setup) (P T R : ℕ) (S : Set ℤ) (h : ℝ) (ω : Inputs) :=
  {r | ∃ j ∈ S, Feasible c P T R ω j (h*j-r)}

def value (c : Setup) (P T R : ℕ) (S : Set ℤ) (h : ℝ) (ω : Inputs) :=
  sSup (scores c P T R S h ω)

def X (c : Setup) (P T R : ℕ) := value c P T R Set.univ

variable {c : Setup} {P J T R R' : ℕ} {ω : Inputs} {j : ℤ} {q h : ℝ} {S : Set ℤ}

theorem Feasible.cost_bound (c : Setup) (P T R : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ω j q, Feasible c P T R ω j q → |q| ≤ D := by
  obtain ⟨D,hD,hd⟩ := c.cost_bounded (R*T)
  exact ⟨D,hD,fun ω _ _ ⟨_,p,hp,hs⟩ => hd P 0 _ _ ω _ p hp hs⟩

theorem Feasible.displacement (h : Feasible c P T R ω j q) : |(j:ℝ)| ≤ R*T := by
  exact_mod_cast h.1

theorem Feasible.mono (h : Feasible c P T R ω j q) (hr : R ≤ R') :
    Feasible c P T R' ω j q := by
  obtain ⟨hj,p,hp,hv⟩ := h
  exact ⟨hj.trans (by gcongr),p,hp,fun u hu => Setup.square_mono (Nat.mul_le_mul_right T hr)
    (hv u hu)⟩

theorem Feasible.lower (hq : Feasible c P T R ω j q) (hs : Spacing J P) :
    -c.saving P (margin (R*T) P) 0 ω - 4*c.localBudget P (margin (R*T) P) 0 ω ≤ q := by
  obtain ⟨_,p,hp,hv⟩ := hq
  exact Setup.local_payment hs le_rfl (.inl rfl) (.inl rfl) hp hv

theorem Feasible.reflect (h : Feasible c P T R ω j q) : Feasible c P T R (flip ω) (-j) q := by
  obtain ⟨hj,p,hp,hv⟩ := h
  have hh := hp.reflect
  rw [← c.junction_reflect,← c.junction_reflect] at hh
  refine ⟨by rwa [abs_neg],_,hh,?_⟩
  intro u hu
  have hx (v : Vertex) (hw : v ∈ c.square 0 (R*T)) : v.flip ∈ c.square 0 (R*T) :=
    (c.square_reflect 0 _ _).mpr hw
  rcases List.mem_cons.mp hu with rfl|hu
  · rw [show (0 : Point) = mirror 0 by rfl, c.node_reflect]
    exact hx _ (hv _ List.mem_cons_self)
  obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hu
  exact hx _ (hv _ (List.mem_cons_of_mem _ hv'))

theorem Feasible.of_plan {w : List Point} (hs : Spacing J P)
    (hr : 2 ≤ R) (ht : 3*P+2 ≤ T) (h : Plan J 0 (finish T j) w) (ω : Inputs) :
    ∃ q, Feasible c P T R ω j q ∧ |q| ≤ c.chargeList P w ω := by
  have hR := Nat.mul_le_mul_right T hr
  have hx := h.cone
  simp only [Cone,finish,Prod.fst_zero,Prod.snd_zero,sub_zero] at hx
  obtain ⟨q,p,hp,hq,hv⟩ := c.connect_near hs h ω
  simp only [Prod.fst_zero,finish,sub_zero,Int.toNat_natCast] at hv
  exact ⟨q,⟨hx.trans (by exact_mod_cast (show T ≤ R*T by omega)),p,hp,
    fun u hu => Setup.square_mono (by omega) (c.around_square _ _ (hv u hu))⟩,hq⟩

theorem backup_plan (hs : Spacing J P) (ht : 3*P+2 ≤ T) :
    ∃ w, Plan J 0 (finish T 0) w := by
  apply plan_slow hs
  · simp only [finish,Prod.fst_zero,sub_zero]; have := hs.wide; omega
  simp [finish]

theorem allowed (c : Setup) (hs : Spacing J P) (hr : 2 ≤ R) (ht : 3*P+2 ≤ T) :
    Allowed c P T R Set.univ := by
  obtain ⟨w,hw⟩ := backup_plan hs ht
  intro ω
  obtain ⟨q,hq,_⟩ := Feasible.of_plan (c := c) hs hr ht hw ω
  exact ⟨0,Set.mem_univ _,q,hq⟩

theorem Feasible.score (hq : Feasible c P T R ω j q) (hj : j ∈ S) (h : ℝ) :
    h*j-q ∈ scores c P T R S h ω :=
  ⟨j,hj,by rwa [sub_sub_cancel]⟩

theorem scores_finite (c : Setup) (P T R : ℕ) (S : Set ℤ) (h : ℝ) (ω : Inputs) :
    (scores c P T R S h ω).Finite := by
  let O (j : ℤ) := c.offers (c.square 0 (R*T)) (c.junction P 0 ω)
    (c.junction P (finish T j) ω) ω
  have hf (j : ℤ) : (O j).Finite := c.offers_finite _ _ _ _
  apply ((Set.finite_Icc (-((R:ℤ)*T)) ((R:ℤ)*T)).biUnion
    (fun j _ => (hf j).image (fun r => h*j+r))).subset
  rintro r ⟨j,_,hj,p,hp,hv⟩
  exact Set.mem_biUnion (abs_le.mp hj) ⟨-(h*j-r),⟨p,by rwa [neg_neg],hv⟩,by ring⟩

theorem Allowed.value_mem (ha : Allowed c P T R S) (h : ℝ) (ω : Inputs) :
    value c P T R S h ω ∈ scores c P T R S h ω := by
  obtain ⟨j,hj,q,hq⟩ := ha ω
  exact Set.Nonempty.csSup_mem ⟨_,hq.score hj h⟩ (scores_finite c P T R S h ω)

theorem Feasible.le_value (hq : Feasible c P T R ω j q) (hj : j ∈ S) (h : ℝ) :
    h*j-q ≤ value c P T R S h ω :=
  le_csSup (scores_finite _ _ _ _ _ _ _).bddAbove (hq.score hj h)

theorem Feasible.le_X (hq : Feasible c P T R ω j q) (h : ℝ) :
    h*j-q ≤ X c P T R h ω := hq.le_value (Set.mem_univ _) h

end
end KPZ.Tests
