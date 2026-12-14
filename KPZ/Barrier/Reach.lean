module

public import KPZ.Barrier.Track

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open scoped Classical

variable {n i j k : ℕ} {ω ν : Sample n} {Z : Zone} {φ : ℤ → ℝ} {a b : ℝ}
  {P : Track} {x : ℤ} {S U : Set ℤ}

def Success (Z : Zone) (ω : Sample n) (S U : Set ℤ) (a : ℝ) : Prop :=
  ∃ P, Walk Z ω 0 n P ∧ P.site 0 ∈ S ∧ P.site n ∈ U ∧ Low P 0 n a

def Reach (Z : Zone) (ω : Sample n) (φ : ℤ → ℝ) (i : ℕ) (x : ℤ) (a : ℝ) : Prop :=
  ∃ P, Walk Z ω 0 i P ∧ P.site i = x ∧ Low P 0 i (a - φ (P.site 0))

def Blocked (Z : Zone) (φ : ℤ → ℝ) (U : Set ℤ) (a : ℝ) (ω : Sample n) :=
  ∀ x ∈ U, ¬Reach Z ω φ n x a

theorem Success.mono (h : Success Z ω S U a) (hab : a ≤ b) : Success Z ω S U b := by
  obtain ⟨P,hp,hs,hu,hl⟩ := h
  exact ⟨P,hp,hs,hu,hl.mono hab⟩

theorem Reach.mono (h : Reach Z ω φ i x a) (hab : a ≤ b) : Reach Z ω φ i x b := by
  obtain ⟨P,hp,he,hl⟩ := h
  exact ⟨P,hp,he,hl.mono (by linarith)⟩

theorem Reach.mem (h : Reach Z ω φ i x a) : x ∈ Z.domain := by
  obtain ⟨P,hp,rfl,_⟩ := h
  exact hp.1 i (by omega) le_rfl

theorem Blocked.anti (h : Blocked Z φ U b ω) (hab : a ≤ b) : Blocked Z φ U a ω :=
  fun x hx hr => h x hx (hr.mono hab)

theorem reach_source (hx : x ∈ Z.domain) (ha : φ x ≤ a) :
    Reach Z ω φ 0 x a := by
  refine ⟨stay x,stay_walk hx (by omega),rfl,?_⟩
  apply (stay_low x 0 0).mono
  simpa [stay] using sub_nonneg.mpr ha

theorem reach_prefix (hp : Walk Z ω 0 i P) (hl : Low P 0 i (a - φ (P.site 0)))
    (h : j ≤ i) : Reach Z ω φ j (P.site j) a :=
  ⟨P,hp.sub le_rfl h,rfl,hl.sub le_rfl h⟩

theorem Reach.extend (h : Reach Z ω φ i (P.site i) a) (hij : i ≤ j)
    (hp : Walk Z ω i j P) (hl : Low P i j b) : Reach Z ω φ j (P.site j) (a+b) := by
  obtain ⟨Q,hq,he,hq'⟩ := h
  refine ⟨glue Q P i,hq.glue hp he,site_right he hij,?_⟩
  rw [site_left _ _ (Nat.zero_le i)]
  exact (hq'.glue hl (Nat.zero_le i) hij).mono (by linarith)

theorem Reach.stay (h : Reach Z ω φ i x a) (hi : i < n) :
    Reach Z ω φ (i+1) x (a+speed) := by
  have hl : Low (Barrier.stay x) i (i+1) speed := by
    simpa using stay_low x i (i+1)
  exact h.extend (P := Barrier.stay x) (by omega) (stay_walk h.mem hi) hl

def revealed (Z : Zone) (φ : ℤ → ℝ) (a : ℝ) (ω : Sample n) : Region n :=
  fun i => (Z.domain.filter (fun x => Reach Z ω φ i x a)).biUnion Z.cells

theorem cells_revealed (hi : i < n) (h : Reach Z ω φ i x a) :
    Z.cells x ⊆ revealed Z φ a ω ⟨i,hi⟩ :=
  Finset.subset_biUnion_of_mem _ (Finset.mem_filter.mpr ⟨h.mem,h⟩)

theorem reach_iff (hω : Coherent ω) (hν : Coherent ν)
    (h : observe (revealed Z φ a ω) ω = observe (revealed Z φ a ω) ν) :
    Reach Z ω φ i x a ↔ Reach Z ν φ i x a := by
  constructor
  · rintro ⟨P,hp,he,hl⟩
    exact ⟨P,hp.transfer (fun k _ hk hk' =>
      agree hω hν h _ (cells_revealed hk' (reach_prefix hp hl hk.le))),he,hl⟩
  induction i using Nat.strong_induction_on generalizing x with
  | ind i ih =>
    rintro ⟨P,hp,he,hl⟩
    exact ⟨P,hp.transfer (fun k _ hk hk' =>
      (agree hω hν h _ (cells_revealed hk' (ih k hk (reach_prefix hp hl hk.le)))).symm),he,hl⟩

theorem revealed_read (hω : Coherent ω) (hν : Coherent ν)
    (h : observe (revealed Z φ a ω) ω = observe (revealed Z φ a ω) ν) :
    revealed Z φ a ν = revealed Z φ a ω := by
  funext i
  unfold revealed
  exact congrArg (fun B => B.biUnion Z.cells) (Finset.filter_congr fun _ _ =>
    (reach_iff hω hν h).symm)

theorem blocked_read (hω : Coherent ω) (hν : Coherent ν)
    (hb : Blocked Z φ U a ω)
    (h : observe (revealed Z φ a ω) ω = observe (revealed Z φ a ω) ν) :
    Blocked Z φ U a ν :=
  fun x hx hr => hb x hx ((reach_iff hω hν h).mpr hr)

end
end KPZ.Barrier
