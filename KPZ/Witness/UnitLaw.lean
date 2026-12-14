module

public import KPZ.Witness.Transfer
public import KPZ.Grid

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

open scoped NNReal

variable {X Y : Type*} [MeasurableSpace X] [Countable X] [DiscreteMeasurableSpace X]
  [MeasurableSpace Y] [Countable Y] [DiscreteMeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]

theorem map_ticks {f : X → Y} (hf : MeasurePreserving f μ ν) (n : ℕ) :
    MeasurePreserving (List.map f) (ticks μ n) (ticks ν n) := by
  have h := (ofFn_ticks ν n).comp
    (measurePreserving_pi (fun _ : Fin n => μ) _ (fun _ => hf))
  refine ⟨.of_discrete,?_⟩
  rw [← (ofFn_ticks μ n).map_eq, Measure.map_map .of_discrete .of_discrete]
  simpa [Function.comp_def,List.map_ofFn] using h.map_eq

theorem Extensible.real_mono {T : Test X} (h : Extensible T) (μ : Measure X)
    [IsProbabilityMeasure μ] (a : ℕ) {m n : ℕ} (hm : m ≤ n) :
    (ticks μ m).real {rs | T a rs} ≤ (ticks μ n).real {rs | T a rs} := by
  rw [← (take_ticks μ hm).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro rs hrs
  change T a (rs.take m) at hrs
  simpa using h.right hrs (rs.drop m)

variable {τ : ℝ≥0} {B : Box} {d m n i : ℕ}

theorem units_law (h : d*τ = 1) (B : Box) (n : ℕ) :
    MeasurePreserving (units d n) (ticks (historyLaw B τ) (n*d))
      (ticks (historyLaw B 1) n) := by
  induction n with
  | zero =>
    rw [zero_mul,ticks_zero,ticks_zero]
    exact ⟨.of_discrete,Measure.map_dirac (f := units d 0) []⟩
  | succ n ih =>
    have hf := flatten_ticks τ d B
    rw [h] at hf
    rw [Nat.succ_mul,add_comm (n*d)]
    exact (cons_ticks _ n).comp ((hf.prod ih).comp (split_ticks _ d (n*d)))

theorem units_window (h : d*τ = 1) (B : Box) (hm : (i+n)*d ≤ m) :
    MeasurePreserving (fun rs : List History => units d n (rs.drop (i*d)))
      (ticks (historyLaw B τ) m) (ticks (historyLaw B 1) n) := by
  rw [add_mul] at hm
  have hd := drop_ticks (historyLaw B τ) (show i*d ≤ m by omega)
  have ht := take_ticks (historyLaw B τ) (show n*d ≤ m-i*d by omega)
  simpa [Function.comp_def,units_take] using (units_law h B n).comp (ht.comp hd)

structure TestsSmall (b s K r p : ℝ) (L : ℕ) (B : Box) : Prop where
  rare : ∀ c : ℤ, (ticks (historyLaw B 1) L).real {rs | RareAt c b K s rs} ≤ p
  free : ∀ c : ℤ, ∀ m : ℝ, m = slopePlus b ∨ m = slopeMinus b →
    (ticks (historyLaw B 1) (3*L)).real {rs | FreeFast c b (6*s) m (r/2) rs} ≤ p/2

namespace Grid

variable {G : Grid} {K r p : ℝ}

theorem test_le (h : G.Fine K r) (hτ : G.d*τ = 1)
    (hu : TestsSmall G.b G.s K r p G.L B) (z : Label) (n : ℕ) :
    (ticks (historyLaw B τ) n).real {rs | G.test K r z 0 rs} ≤ 2*p := by
  let N := n + (G.base z + 3*G.L)*G.d
  let μ := ticks (historyLaw B τ) N
  have hf (m : ℝ) (hm : m = slopePlus G.b ∨ m = slopeMinus G.b) :
      μ.real {rs | G.free r m z rs} ≤ p/2 := by
    have hp := hu.free (G.center z (G.base z)) m hm
    rw [← (units_window hτ B (i := G.base z) (m := N) (by unfold N; omega)).measureReal_preimage
      MeasurableSet.of_discrete.nullMeasurableSet] at hp
    exact hp
  have hr : μ.real {rs | G.rare K z rs} ≤ p := by
    have ht : (G.base z + G.L + G.L)*G.d ≤ N :=
      (Nat.mul_le_mul_right _ (show G.base z + G.L + G.L ≤ G.base z + 3*G.L by omega)).trans
        (Nat.le_add_left _ _)
    have hp := hu.rare (G.center z (G.base z+G.L))
    rw [← (units_window hτ B ht).measureReal_preimage
      MeasurableSet.of_discrete.nullMeasurableSet] at hp
    exact hp
  apply ((G.extensible K r z).real_mono _ _ (show n ≤ N by unfold N; omega)).trans
  rw [show 2*p = p/2 + (p/2+p) by ring]
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add (hf _ (Or.inl rfl))
    ((measureReal_union_le _ _).trans (add_le_add (hf _ (Or.inr rfl)) hr))))
  exact measureReal_mono (fun _ ht => transfer h ht) (measure_ne_top _ _)

end Grid

end
end KPZ.Witness
