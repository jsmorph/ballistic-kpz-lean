module

public import KPZ.Response.Evolution
public import KPZ.Response.Initial

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium

variable {Ω : Type*}

/-- The centered evolution `T_t F` and the gain `G_t(i;F)` of §39. -/
def output (F : ℤ → Ω → ℝ) (t : ℝ≥0) (i : ℤ) (p : Ω × Slice) :=
  evolution (fun j => F j p.1) p.2 i - speed*t

def gain (F : ℤ → Ω → ℝ) (t : ℝ≥0) (i : ℤ) (p : Ω × Slice) :=
  output F t i p - F i p.1

variable {ω η : Slice} {i j : ℤ} {B : Box} {w : List Move}

theorem candidate_le (F : ℤ → Ω → ℝ) (x : Ω) (hω : Regular ω) (i j : ℤ) :
    candidate F i j (x,ω) ≤ evolution (fun j => F j x) ω i := by
  unfold candidate
  cases h : passageScore i j (reverse ω) using WithBot.recBotCoe with
  | bot => simpa using evolution_ge (fun j => F j x) hω i
  | coe k =>
    obtain ⟨B,w,p,e,hs⟩ := score_has_path h
    have he := path_le_evolution (fun j => F j x) hω p
    simpa only [e,hs,WithBot.coe_ne_bot,↓reduceIte,WithBot.unbotD_coe] using he

theorem le_candidate (F : ℤ → Ω → ℝ) (x : Ω) (hω : Regular ω)
    (hp : Path (reverse ω B) i w) :
    F (endpoint i w) x + score w ≤ candidate F i (endpoint i w) (x,ω) := by
  have h : (score w : WithBot ℕ) ≤ passageScore i (endpoint i w) (reverse ω) :=
    (fromSite_score (hω.2 i)).mp ⟨B,w,hp,by rw [endpoint_disp]; ring,le_rfl⟩
  unfold candidate
  cases he : passageScore i (endpoint i w) (reverse ω) using WithBot.recBotCoe with
  | bot => rw [he] at h; exact (WithBot.not_coe_le_bot _ h).elim
  | coe k =>
    rw [he] at h
    simpa only [WithBot.coe_ne_bot,↓reduceIte,WithBot.unbotD_coe,add_le_add_iff_left,Nat.cast_le,
      Nat.cast_id]
      using WithBot.coe_le_coe.mp h

theorem initialOutput_le (F : ℤ → Ω → ℝ) (x : Ω) (hω : Regular ω)
    (t : ℝ≥0) (R : ℕ) (i : ℤ) :
    initialOutput F t R i (x,ω) ≤ output F t i (x,ω) := by
  apply pricedMax_le
  intro j _
  exact add_le_add_left (candidate_le F x hω i j) _

theorem initialOutput_ge (F : ℤ → Ω → ℝ) (x : Ω) (hω : Regular ω)
    (t : ℝ≥0) {R : ℕ} (hp : Path (reverse ω B) i w) (hj : endpoint i w ∈ window i R) :
    F (endpoint i w) x + score w - speed*t ≤ initialOutput F t R i (x,ω) :=
  (sub_le_sub (le_candidate F x hω hp) (le_refl (speed*t))).trans
    (le_pricedMax (candidate F i) hj (fun _ => -(speed*t)) (x,ω))

theorem initialOutput_of_depth (F : ℤ → Ω → ℝ) (x : Ω) (hω : Regular ω)
    (t : ℝ≥0) {R : ℕ} (hd : ∀ B, depth (reverse ω B) i ≤ R) :
    initialOutput F t R i (x,ω) = output F t i (x,ω) := by
  apply le_antisymm (initialOutput_le F x hω t R i)
  obtain ⟨B,w,p,e⟩ := evolution_attained (fun j => F j x) hω i
  rw [output,e]
  apply initialOutput_ge F x hω t p
  rw [mem_window]
  have he := decision_bound i w
  have hl := p.le_depth.trans (hd B)
  omega

theorem gain_split (F : ℤ → Ω → ℝ) (x : Ω) (hω : Regular ω) (hη : Regular η)
    (hj : Regular (join (ω,η))) (s t : ℝ≥0) :
    gain F (s+t) 0 (x,join (ω,η)) =
      gain F s 0 (x,ω) + output (anchor (output F s)) t 0 ((x,ω),η) := by
  let f := fun i => F i x
  have he : (fun i => anchor (output F s) i (x,ω)) =
      fun i => evolution f ω i + (-evolution f ω 0) := by
    funext i
    simp only [f,anchor,output]
    ring
  change evolution f (join (ω,η)) 0 - speed*((s+t : ℝ≥0) : ℝ) - f 0 =
    evolution f ω 0 - speed*s - f 0 +
      (evolution (fun i => anchor (output F s) i (x,ω)) η 0 - speed*t)
  rw [he,evolution_add _ hη,evolution_join _ hω hη hj,NNReal.coe_add]
  ring

variable [MeasurableSpace Ω] {F : ℤ → Ω → ℝ}

theorem output_measurable (hF : ∀ i, Measurable (F i)) (t : ℝ≥0) (i : ℤ) :
    Measurable (output F t i) :=
  ((measurable_pi_apply i).comp (measurable_evolution.comp
    ((Measurable.of_eval fun j => (hF j).comp measurable_fst).prodMk measurable_snd))).sub
    measurable_const

theorem gain_measurable (hF : ∀ i, Measurable (F i)) (t : ℝ≥0) (i : ℤ) :
    Measurable (gain F t i) :=
  (output_measurable hF t i).sub ((hF i).comp measurable_fst)

end Response

end
end KPZ
