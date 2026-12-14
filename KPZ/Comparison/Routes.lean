module

public import KPZ.Comparison.Chains

@[expose] public section

namespace KPZ.Comparison

open Penalty
noncomputable section

def Before (a b : Corner) := a.1 < b.1 ∧ a.2 < b.2

def Run (a b : Corner) (l : List Point) :=
  (∀ z ∈ l, Inside a b z) ∧ l.Pairwise (fun x y => Before (embed x) (embed y))

def optimum (a b : Corner) (f : Point → ℝ) :=
  ⨆ l : {l // Run a b l}, (l.val.map f).sum

variable {a b c : Corner} {z : Point} {l r : List Point} {f g : Point → ℝ}

theorem Before.trans (h : Before a b) (g : Before b c) : Before a c :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩

theorem Inside.left (h : Inside a b z) : Before a (embed z) := ⟨h.1,h.2.2.1⟩

theorem Inside.right (h : Inside a b z) : Before (embed z) b := ⟨h.2.1,h.2.2.2⟩

theorem Inside.of_before (h : Before a (embed z)) (g : Before (embed z) b) : Inside a b z :=
  ⟨h.1,g.1,h.2,g.2⟩

theorem Run.ordered (h : Run a b l) :
    l.Pairwise (fun x y => x.1 ≤ y.1 ∧ x.2 ≤ y.2 ∧ x ≠ y) := by
  apply List.Pairwise.imp _ h.2
  intro x y hxy
  simp only [Before,embed,Int.cast_lt] at hxy
  exact ⟨hxy.1.le,hxy.2.le,fun he => hxy.1.ne (congrArg Prod.fst he)⟩

instance (a b : Corner) : Finite {l // Run a b l} := by
  apply finite_lists (Finset.Icc (⌊a.1⌋,⌊a.2⌋) (⌈b.1⌉,⌈b.2⌉)) _ _ (fun _ h => h.ordered)
  intro l h z hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.1 z hz
  rw [Finset.mem_Icc]
  exact ⟨⟨Int.floor_mono h₁.le |>.trans (Int.floor_intCast _).le,
    Int.floor_mono h₃.le |>.trans (Int.floor_intCast _).le⟩,
    ⟨(Int.ceil_intCast _).ge.trans (Int.ceil_mono h₂.le),
      (Int.ceil_intCast _).ge.trans (Int.ceil_mono h₄.le)⟩⟩

instance (a b : Corner) : Nonempty {l // Run a b l} := ⟨⟨[],by simp [Run]⟩⟩

theorem Run.le_optimum (h : Run a b l) (f : Point → ℝ) :
    (l.map f).sum ≤ optimum a b f :=
  le_ciSup (f := fun l : {l // Run a b l} => (l.val.map f).sum)
    (Finite.bddAbove_range _) ⟨l,h⟩

theorem optimum_max (a b : Corner) (f : Point → ℝ) :
    ∃ l, Run a b l ∧ optimum a b f = (l.map f).sum := by
  obtain ⟨l,hl⟩ := Finite.exists_max (fun l : {l // Run a b l} => (l.val.map f).sum)
  exact ⟨l,l.prop,le_antisymm (ciSup_le hl) (l.prop.le_optimum _)⟩

theorem optimum_nonneg (a b : Corner) (f : Point → ℝ) : 0 ≤ optimum a b f :=
  (show Run a b [] by simp [Run]).le_optimum f

theorem optimum_mono (hf : ∀ y, Inside a b y → f y ≤ g y) :
    optimum a b f ≤ optimum a b g := by
  obtain ⟨l,hl,he⟩ := optimum_max a b f
  rw [he]
  exact (List.sum_le_sum (fun z hz => hf z (hl.1 z hz))).trans (hl.le_optimum _)

theorem Run.append (h : Run a c l) (g : Run c b r) (hac : Before a c) (hcb : Before c b) :
    Run a b (l++r) := by
  refine ⟨?_,List.pairwise_append.mpr ⟨h.2,g.2,?_⟩⟩
  · intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact Inside.of_before (h.1 y hy).left ((h.1 y hy).right.trans hcb)
    exact Inside.of_before (hac.trans (g.1 y hy).left) (g.1 y hy).right
  exact fun x hx y hy => (h.1 x hx).right.trans (g.1 y hy).left

theorem Run.through (h : Run a (embed z) l) (g : Run (embed z) b r) (hz : Inside a b z) :
    Run a b (l++z::r) := by
  have hv := h.append g hz.left hz.right
  refine ⟨?_,List.pairwise_append.mpr ⟨h.2,List.pairwise_cons.mpr
    ⟨fun y hy => (g.1 y hy).left,g.2⟩,?_⟩⟩
  · intro y hy
    simp only [List.mem_append,List.mem_cons] at hy
    rcases hy with hy|rfl|hy
    · exact hv.1 _ (List.mem_append_left _ hy)
    · exact hz
    exact hv.1 _ (List.mem_append_right _ hy)
  intro x hx y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact (h.1 x hx).right
  exact (h.1 x hx).right.trans (g.1 y hy).left

theorem optimum_add (hac : Before a c) (hcb : Before c b) (f : Point → ℝ) :
    optimum a c f + optimum c b f ≤ optimum a b f := by
  obtain ⟨l,hl,he⟩ := optimum_max a c f
  obtain ⟨r,hr,hg⟩ := optimum_max c b f
  simpa only [he,hg,List.map_append,List.sum_append] using
    (hl.append hr hac hcb).le_optimum f

theorem optimum_through (hz : Inside a b z) (f : Point → ℝ) :
    optimum a (embed z) f + (f z + optimum (embed z) b f) ≤ optimum a b f := by
  obtain ⟨l,hl,he⟩ := optimum_max a (embed z) f
  obtain ⟨r,hr,hg⟩ := optimum_max (embed z) b f
  simpa only [he,hg,List.map_append,List.sum_append,List.map_cons,List.sum_cons] using
    (hl.through hr hz).le_optimum f

end
end KPZ.Comparison
