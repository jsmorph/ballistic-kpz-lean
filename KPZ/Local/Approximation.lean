module

public import KPZ.Local.Projection

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

def Approx (Λ : ℕ) (S : Set Point) (F : Inputs → ℝ) (b : ℝ) : Prop :=
  ∃ G, Regular Λ G ∧ Uses S G ∧ Small Λ (F-G) b

variable {Λ : ℕ} {S T A B : Set Point} {F G M N P Q : Inputs → ℝ} {a b c d : ℝ}

theorem Small.project_sub (h : Small Λ (F-G) b) (hf : Regular Λ F) (hg : Regular Λ G)
    (S : Set Point) : Small Λ (project Λ S F - project Λ S G) b :=
  (h.projected S).congr_ae ((hf.projected S).sub (hg.projected S)).meas (hf.project_sub hg S)

namespace Approx

theorem regular (h : Approx Λ S F b) : Regular Λ F := by
  obtain ⟨G,hg,_,he⟩ := h
  simpa only [sub_add_cancel] using he.toRegular.add hg

theorem enlarge (h : Approx Λ S F b) (hs : S ⊆ T) : Approx Λ T F b := by
  obtain ⟨G,hg,hu,he⟩ := h
  exact ⟨G,hg,hu.mono hs,he⟩

theorem mono (h : Approx Λ S F a) (hle : a ≤ b) : Approx Λ S F b := by
  obtain ⟨G,hg,hu,he⟩ := h
  exact ⟨G,hg,hu,he.mono hle⟩

theorem congr (h : Approx Λ S F b) (he : ∀ ω, F ω = G ω) : Approx Λ S G b :=
  funext he ▸ h

theorem add (h : Approx Λ S F a) (k : Approx Λ S G b) : Approx Λ S (F+G) (a+b) := by
  obtain ⟨U,hu,hu',h⟩ := h
  obtain ⟨V,hv,hv',k⟩ := k
  exact ⟨U+V,hu.add hv,fun ω η he => congrArg₂ (·+·) (hu' ω η he) (hv' ω η he),
    (h.add k).congr fun ω => by simp only [Pi.add_apply,Pi.sub_apply]; ring⟩

theorem neg (h : Approx Λ S F b) : Approx Λ S (-F) b := by
  obtain ⟨G,hg,hu,he⟩ := h
  exact ⟨-G,⟨hg.meas.neg,hg.int.neg⟩,fun ω η hh => congrArg Neg.neg (hu ω η hh),
    he.neg.congr fun ω => by simp only [Pi.neg_apply,Pi.sub_apply]; ring⟩

theorem sub (h : Approx Λ S F a) (k : Approx Λ S G b) : Approx Λ S (F-G) (a+b) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem close (h : Approx Λ S F b) : Small Λ (F-project Λ S F) (2*b) := by
  have hf := h.regular
  obtain ⟨G,hg,hu,he⟩ := h
  have hp := he.project_sub hf hg S
  rw [hu.project_eq] at hp
  rw [two_mul]
  exact (he.sub hp).congr fun ω => by simp only [Pi.sub_apply]; ring

theorem outside (h : Approx Λ Sᶜ F b) (h₀ : (∫ ω, F ω ∂inputs Λ) = 0) :
    Small Λ (project Λ S F) (2*b) := by
  have hf := h.regular
  obtain ⟨G,hg,hu,he⟩ := h
  have hp := he.project_sub hf hg S
  have hm := he.const_mean
  simp only [Pi.sub_apply] at hm
  rw [integral_sub hf.int hg.int,h₀] at hm
  rw [hu.project_disjoint disjoint_compl_left] at hp
  rw [two_mul]
  exact (hp.sub hm).congr fun ω => by simp only [Pi.sub_apply]; ring

theorem strip (h : Approx Λ (S \ T)ᶜ F b) (ht : T ⊆ S) :
    Small Λ (project Λ S F-project Λ T F) (2*b) := by
  have hf := h.regular
  obtain ⟨G,hg,hu,he⟩ := h
  have hp := he.project_sub hf hg S
  have hq := he.project_sub hf hg T
  have heq : project Λ S G = project Λ T G :=
    hu.project_congr (fun p hp => ⟨fun hs => by_contra fun hh => hp ⟨hs,hh⟩,fun h => ht h⟩) _
  rw [heq] at hp
  rw [two_mul]
  exact (hp.sub hq).congr fun ω => by simp only [Pi.sub_apply]; ring

end Approx

/-- Comparison of projected increments.  The two exterior references have equal means. -/
theorem projection_estimate
    (h₁ : Approx Λ (A ∩ B) (M-N) a) (h₂ : Approx Λ (A ∩ B)ᶜ (P-Q) b)
    (h₃ : Approx Λ (A \ (A ∩ B))ᶜ (M-P) c) (h₄ : Approx Λ (B \ (A ∩ B))ᶜ (N-Q) d)
    (h₀ : (∫ ω, (P-Q) ω ∂inputs Λ) = 0) :
    Small Λ ((M-project Λ A (M-P))-(N-project Λ B (N-Q))) (2*(a+b+c+d)) := by
  have he := ((h₁.close.add (h₂.outside h₀)).sub (h₃.strip Set.inter_subset_left)).add
    (h₄.strip Set.inter_subset_right)
  rw [show 2*a+2*b+2*c+2*d = 2*(a+b+c+d) by ring] at he
  have hf := h₁.regular.project_sub h₂.regular (A ∩ B)
  have hg := h₃.regular.project_sub h₄.regular (A ∩ B)
  rw [show (M-P)-(N-Q) = (M-N)-(P-Q) by abel] at hg
  have ht := hf.symm.trans hg
  apply he.congr_ae
  · rw [show (M-project Λ A (M-P))-(N-project Λ B (N-Q)) =
        (M-N)-(project Λ A (M-P)-project Λ B (N-Q)) by abel]
    exact (h₁.regular.sub ((h₃.regular.projected _).sub (h₄.regular.projected _))).meas
  filter_upwards [ht] with ω hω
  simp only [Pi.add_apply,Pi.sub_apply] at hω ⊢
  linarith

end
end KPZ.Local
