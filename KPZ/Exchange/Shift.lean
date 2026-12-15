module

public import KPZ.Exchange.Local
public import KPZ.Bracket.Control

@[expose] public section

namespace KPZ.Exchange

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ : LineLaw} {P Q R : FieldLaw} {n m : ℕ} {s t r : Time}
  {p q y x z u δ D : ℝ} {f g : Line} {F G : Passage} {w : Pair}

open Flat (Double)
open TiltLaw (advance more)
variable {h : ℝ} {v : Double}

def Shift (f g : Line) : Prop := ∃ c, ∀ x, g x = f x+c

theorem Shift.trans {k : Line} (hf : Shift f g) (hg : Shift g k) : Shift f k := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun x => by rw [hb,ha,add_assoc]⟩

theorem shifted (s : Time) (p : ℝ) (w : Pair) :
    Shift (advance s p w + linearDrift p) (full s p w) :=
  ⟨full s p w 0,fun x => by rw [advance_eq,sub_add_cancel]⟩

private theorem shift_restricted {c : ℝ} (he : ∀ x, g x = f x+c)
    (F : Passage) (s : Time) (n : ℕ) (y : ℝ) :
    restricted n s (g,F) y = restricted n s (f,F) y + c := by
  obtain ⟨⟨x,hx,he₁⟩,hl⟩ := restricted_max n s (f,F) y
  obtain ⟨⟨z,hz,he₂⟩,hu⟩ := restricted_max n s (g,F) y
  have hf := hl (mem_image_of_mem _ hz)
  have hg := hu (mem_image_of_mem _ hx)
  simp only [offer,he] at he₁ he₂ hf hg
  linarith

theorem Shift.stable (he : Shift f g) (hl : localized s (f,F)) :
    localized s (g,F) := by
  obtain ⟨c,hc⟩ := he
  intro N
  obtain ⟨m,hm⟩ := hl N
  refine ⟨m,fun n hn y hy => ?_⟩
  rw [shift_restricted hc,shift_restricted hc,hm n hn y hy]

theorem shift_evolve {c : ℝ} (he : ∀ x, g x = f x+c)
    (hl : localized s (f,F)) (y : ℝ) :
    Profiles.evolve s (g,F) y = Profiles.evolve s (f,F) y + c := by
  obtain ⟨n,h₁,h₂⟩ := ((hl.windows y).and
    ((Shift.stable ⟨c,he⟩ hl).windows y)).exists
  rw [← h₁,← h₂,shift_restricted he]

theorem Shift.next (he : Shift f g) (hl : localized s (f,F)) :
    Shift (Profiles.evolve s (f,F)) (Profiles.evolve s (g,F)) := by
  obtain ⟨c,hc⟩ := he
  exact ⟨c,shift_evolve hc hl⟩

theorem Shift.capped (he : Shift f g) (hc : Capped t y u (f,F)) : Capped t y u (g,F) := by
  refine ⟨he.stable hc.stable,?_⟩
  obtain ⟨c,h⟩ := he
  obtain ⟨z,hz,ho⟩ := hc.optimum
  refine ⟨z,hz,?_⟩
  rw [shift_evolve h hc.stable,← ho]
  simp only [offer,h]
  ring

theorem Shift.near (he : Shift f g) (hn : Near r u h (f,F)) : Near r u h (g,F) := by
  refine ⟨he.stable hn.stable,?_,?_⟩
  · obtain ⟨c,hc⟩ := he
    intro z hz
    rw [shift_evolve hc hn.stable,hc,add_sub_add_right_eq_sub]
    exact hn.change z hz
  obtain ⟨c,hc⟩ := he
  intro z hz
  obtain ⟨x,hx,ho⟩ := hn.optimum z hz
  refine ⟨x,hx,?_⟩
  rw [shift_evolve hc hn.stable,← ho]
  simp only [offer,hc]
  ring

def advanced (s t : Time) (p : ℝ) (v : Double) : Line :=
  advance t p (advance s p v.1,v.2)

theorem advanced_law (hq : Normalized σ Q) (hp : Normalized σ P) (s t : Time) (p : ℝ) :
    MeasurePreserving (advanced s t p) ((σ.prod Q).prod P : Measure Double) σ :=
  (hp.stationary t p).comp ((hq.stationary s p).prod (MeasurePreserving.id _))

theorem full_local (hq : Normalized σ Q) (hp : Normalized σ P) (s t : Time) (p : ℝ) :
    ∀ᵐ v ∂((σ.prod Q).prod P : Measure Double),
      localized t (full s p v.1,v.2) ∧
      Shift (advanced s t p v + linearDrift p) (Profiles.evolve t (full s p v.1,v.2)) := by
  have hm : MeasurePreserving (fun v : Double => (advance s p v.1,v.2))
      ((σ.prod Q).prod P : Measure Double) (σ.prod P) :=
    (hq.stationary s p).prod (MeasurePreserving.id _)
  filter_upwards [hm.quasiMeasurePreserving.ae (Bracket.stable hp t)] with v hv
  have h := hv.linear p
  exact ⟨(shifted _ _ _).stable h,(shifted _ _ _).trans ((shifted _ _ _).next h)⟩

end

end KPZ.Exchange
