module

public import KPZ.Sharp.Packing.Completion
public import KPZ.Sharp.Slot

@[expose] public section

namespace KPZ.Sharp.Packing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower ProbabilityTheory

variable {g : Grid} {c : Setup} {b : ℝ} {s : Bool} {ω η : Inputs} {p : Point}
  {v : Vertex} {i j : ℤ}

def lane (g : Grid) (c : Setup) (b : ℝ) :=
  {p : Point | |across c (origin p)-b| ≤ 3*g.s}

def sample (g : Grid) (c : Setup) (b : ℝ) (s : Bool) :=
  complete c.Λ s (lane g c b)

theorem sample_law (g : Grid) (c : Setup) (b : ℝ) (s : Bool) :
    MeasurePreserving (sample g c b s) (inputs c.Λ) (inputs c.Λ) :=
  complete_law _ _ _

theorem sample_independent (g : Grid) (c : Setup) (b : ℝ) :
    IndepFun (sample g c b false) (sample g c (b+10*g.s) true) (inputs c.Λ) := by
  apply complete_independent
  apply Set.disjoint_left.mpr
  intro p hx hy
  rw [lane,Set.mem_ofPred_eq,abs_le] at hx hy
  linarith only [hx,hy,g.s_pos]

theorem sample_uses {α : Type*} {S : Set Point} {F : Inputs → α} (h : Uses S F)
    (g : Grid) (c : Setup) (b : ℝ) (s : Bool) : Uses S (fun ω => F (sample g c b s ω)) :=
  fun _ _ he => h _ _ fun p hp => complete_agree _ _ _ (he p hp)

theorem sample_small {F : Inputs → ℝ} {K : ℝ} (h : Small c.Λ F K)
    (g : Grid) (b : ℝ) (s : Bool) : Small c.Λ (fun ω => F (sample g c b s ω)) K := by
  have hs := sample_law g c b s
  refine ⟨⟨h.meas.comp hs.measurable,hs.integrable_comp_of_integrable h.int⟩,?_⟩
  exact (integral_preserving hs (continuous_abs.measurable.comp h.meas)).le.trans h.bound

theorem sample_bit (h : |across c (.site i j)-b| ≤ 3*g.s) (ω : Inputs) (s : Bool) :
    (sample g c b s ω).1 i j = ω.1 i j :=
  complete_bit _ _ _ (p := (i,j)) h

theorem sample_shift (g : Grid) (c : Setup) (b : ℝ) (s : Bool) (ω : Inputs) (p : Point) :
    sample g c b s (shift p ω) = shift p (sample g c (b+across c (origin p)) s ω) := by
  apply complete_shift
  intro z
  have he : across c (origin (z+p)) = across c (origin z)+across c (origin p) := by
    rw [show origin (z+p) = (origin z).shift p by rfl,across,time_shift,space_shift,
      across,across]
    simp only [origin,time_site,space_site]
    ring
  rw [lane,lane,Set.mem_ofPred_eq,Set.mem_ofPred_eq,he,add_sub_add_right_eq_sub]

theorem sample_later (g : Grid) (c : Setup) (b : ℝ) (s : Bool) (ω : Inputs) (i : ℤ) :
    sample g c b s (later c i ω) = later c i (sample g c b s ω) := by
  have he : across c (origin (slot c i)) = 0 := by
    rw [slot,across,(origin_coords c i 0).1,(origin_coords c i 0).2]; simp
  rw [later,sample_shift,he,add_zero]

theorem walkPay_sites (Λ : ℕ) {v : Vertex} {p : List Vertex}
    (h : ∀ i j, Vertex.site i j ∈ v::p → ω.1 i j = η.1 i j) :
    walkPay Λ ω.1 v p = walkPay Λ η.1 v p := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih =>
    rw [walkPay,walkPay,ih (v := a) (fun i j he => h i j (List.mem_cons_of_mem _ he))]
    cases v with
    | mid => rfl
    | site i j =>
      have hx := h i j List.mem_cons_self
      cases a <;> simp only [arcPay,pay,hx]

theorem follows_sample {a d : Marked} {q : ℝ} {p : List Vertex}
    (h : c.Follows (sample g c b s ω) a d q p)
    (he : ∀ v ∈ a.point::p, |across c v-b| ≤ 3*g.s) :
    c.Follows ω a d q p := by
  have hm := h.pay
  obtain ⟨_,hw,_⟩ := h
  refine ⟨_,hw.replace _ _,?_⟩
  rw [← walkPay_sites (ω := sample g c b s ω) (η := ω) c.Λ (v := a.point) (p := p)
    (fun i j hv => sample_bit (he _ hv) ω s)]
  exact hm

end
end KPZ.Sharp.Packing
