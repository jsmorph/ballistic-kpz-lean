module

public import KPZ.FreeWindow.Piece
public import KPZ.FreeWindow.Records

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

open Response HeightMoments

variable {P : ℝ → List Move} {l : List Move} {z H : ℝ}

open Comparison.Endpoint

variable {M J : ℕ} {δ C : ℝ}

theorem prepend (hw : Regular w) (hb : |b| < 1) (hs : 1 ≤ (s:ℝ))
    (hm : 2*(M:ℝ) ≤ s) (hm' : 0 < M)
    (h : Short.part b ε (b*a) M (read w a (a+M) (KPZ.window ⌊b*a⌋ (10*M))))
    (ht : Reached w b ε (a+M) s M n) : Reached w b ε a s M (M+n) := by
  obtain ⟨x,hx,h₁,h₂⟩ := piece hw hb hs hm hm' h
  obtain ⟨y,hy,h₃⟩ := ht
  rw [← h₁] at hy
  refine ⟨x++y,?_,?_⟩
  · rw [Nat.cast_add,← add_assoc]
    exact hx.append hw (by simp) (by simp) hy
  rw [score_append,Nat.cast_add,Nat.cast_add]
  linarith

theorem reach (hb : |b| < 1) (hs : 1 ≤ (s:ℝ)) (he : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hm : 2*(M:ℝ) ≤ s) (hm' : 0 < M)
    (hp : ∀ c : ℝ, (historyLaw (KPZ.window ⌊c⌋ (10*M)) M).real
      {r | ¬Short.part b ε c M r} ≤ δ)
    (ha : 0 ≤ a) (hn : n ≤ J*M) :
    Except process (J*δ) (fun ξ => Reached (clocksAt ξ) b ε a s M n) := by
  have hwait (a : ℝ) (n J : ℕ) (hl : n ≤ M) :
      Except process (J*δ) (fun ξ => Reached (clocksAt ξ) b ε a s M n) :=
    (Except.of_ae (regular_history.mono fun _ hw => wait hw hb hs he hm hl a)).mono
      (mul_nonneg (Nat.cast_nonneg J) hδ)
  induction J generalizing n a with
  | zero =>
    rw [zero_mul] at hn
    exact hwait _ _ _ (hn.trans (Nat.zero_le _))
  | succ J ih =>
    by_cases hl : n ≤ M
    · exact hwait _ _ _ hl
    rw [Nat.succ_mul] at hn
    have h₁ := ih (a := a+M) (n := n-M) (by positivity) (by omega)
    have h₂ := read_law ha (by simp : a ≤ a+M)
    rw [add_sub_cancel_left,Real.toNNReal_natCast] at h₂
    have h₃ : Except (historyLaw (KPZ.window ⌊b*a⌋ (10*M)) M) δ
        (Short.part b ε (b*a) M) := hp _
    have h₄ := h₃.pull ((clocks_in M _).comp h₂)
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    apply (h₄.and h₁).eventually
    filter_upwards [regular_history] with ξ hw h
    have h₅ := prepend hw hb hs hm hm' h.1 h.2
    rwa [Nat.add_sub_of_le (by omega : M ≤ n)] at h₅

theorem Reached.confined (h : Reached w b ε 0 s M n)
    (hk : ε*n + 9*M < K*s) : Confined b K s n w := by
  obtain ⟨l,⟨P,hp,hx,he⟩,hs⟩ := h
  rw [zero_add] at hp hx he
  refine ⟨_,P,hp,hx,?_⟩
  rw [gain,he]
  linarith

end
end KPZ.FreeWindow
