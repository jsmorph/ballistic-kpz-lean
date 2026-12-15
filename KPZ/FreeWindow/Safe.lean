module

public import KPZ.FreeWindow.Window
public import KPZ.Comparison.Endpoint.Events

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

open Comparison.Endpoint

variable {τ z z' l h : ℝ}

def defect (b m : ℝ) (π : ℝ → ℤ) (g : ℝ → ℕ) (a d : ℝ) :=
  profile b*(d-a)+m*((π d:ℝ)-π a-b*(d-a))-((g d:ℝ)-g a)

theorem add_defect (b m : ℝ) (π : ℝ → ℤ) (g : ℝ → ℕ) (a d e : ℝ) :
    defect b m π g a e = defect b m π g a d + defect b m π g d e := by
  unfold defect
  ring

def Safe (w : ℝ → Slice) (b c R m z l h : ℝ) :=
  ∀ ⦃a d : ℝ⦄ ⦃π : ℝ → ℤ⦄ ⦃g : ℝ → ℕ⦄, l ≤ a → a ≤ d → d ≤ h →
    Allowed w a d π g → OnStrip b c 0 R a d π → -z ≤ defect b m π g a d

theorem Safe.append (hl : Safe w b c R m z l τ) (hr : Safe w b c R m z' τ h)
    (hz : 0 ≤ z) (hz' : 0 ≤ z') : Safe w b c R m (z+z') l h := by
  intro a d π g ha had hd hp hx
  rcases le_total d τ with ht|ht
  · exact le_trans (by linarith : -(z+z') ≤ -z) (hl ha had ht hp hx)
  rcases le_total τ a with hu|hu
  · exact le_trans (by linarith : -(z+z') ≤ -z') (hr hu had hd hp hx)
  rw [add_defect b m π g a τ d,neg_add]
  exact add_le_add (hl ha hu le_rfl (hp.sub le_rfl ht) (hx.sub le_rfl ht))
    (hr le_rfl ht hd (hp.sub hu le_rfl) (hx.sub hu le_rfl))

theorem safe (hw : Regular w) (hs : Simple w) (hb : |b| < 1) (hS : R+2 ≤ A)
    (hB : Covers B (c+b*τ) b A n)
    (h : ¬FreeFast (c+b*τ) b A m z (slices (blocks w τ n) B)) :
    Safe w b c R m (z+2*|profile b-m*b|) τ (τ+n) := by
  intro a d π g ha had hd hp hx
  by_contra! h₁
  apply h
  apply window hw hs hb hp _ hS hB ha had hd
  · unfold defect at h₁
    linarith
  intro u hu
  rw [show c+b*τ+b*(u-τ) = c+b*(u-0) by ring]
  exact hx u hu

theorem precise (hb : |b| < 1) (hS : R+2 ≤ A)
    (h : ∀ᶠ B : Box in atTop, (grid 1 n).real
      {ω | FreeFast (c+b*τ) b A m z (slices ω B)} ≤ q) (ht : 0 ≤ τ) :
    Except process q (fun ξ => Safe (clocksAt ξ) b c R m (z+2*|profile b-m*b|) τ (τ+n)) := by
  obtain ⟨B,hB,hg⟩ := ((eventually_covers (c+b*τ) b A n).and h).exists
  have he : Except (grid 1 n) q (fun ω => ¬ FreeFast (c+b*τ) b A m z (slices ω B)) := by
    simpa only [Comparison.Endpoint.Except,not_not] using hg
  apply (he.pull (blocks_law ht n)).eventually
  filter_upwards [regular_history,simple_ae history exact_history regular_history] with ξ hw hs
  exact safe hw hs hb hS hB

end
end KPZ.FreeWindow
