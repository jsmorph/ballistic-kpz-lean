module

public import KPZ.Mixing.Characteristic

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Real

variable {σ : LineLaw} {a b z : ℝ} {φ : Line → ℝ}

def NormalCharacteristic (σ : LineLaw) (φ : Line → ℝ) :=
  ∃ v : ℝ, 0 ≤ v ∧ ∀ t : ℝ,
    characteristic σ (fun f => t * φ f) = (exp (-(v*t^2/2)) : ℂ)

theorem NormalCharacteristic.extend (hp : NormalCharacteristic σ φ)
    (h : RegularLaw σ) (hm : MeanTest σ) (hl : LimitMixing σ)
    (hφ : Earlier a φ) (hab : a ≤ b) (θ : ℝ) :
    NormalCharacteristic σ (extend φ θ a b) := by
  obtain ⟨v,hv,hv'⟩ := hp
  have hd := h.second_pos (by norm_num : (0:ℝ) < 1)
  have h₀ := sub_nonneg.mpr hab
  refine ⟨v+θ^2*second σ 1*(b-a),by positivity,fun t => ?_⟩
  rw [show (fun f => t * Mixing.extend φ θ a b f) =
      Mixing.extend (fun f => t*φ f) (t*θ) a b by ext; simp [Mixing.extend]; ring,
    characteristic_extend h hm hl (hφ.scaled t) hab,hv',factor,← Complex.ofReal_mul,
    ← exp_add,exponent]
  exact congrArg Complex.ofReal (congrArg exp (by ring))

def combination (z : ℝ) (S : Finset ℝ) (w : ℝ → ℝ) (f : Line) :=
  ∑ x ∈ S, w x * gap z x f

theorem earlier_combination (S : Finset ℝ) (w : ℝ → ℝ) (hz : z ≤ a) (h : ∀ x ∈ S, x ≤ a) :
    Earlier a (combination z S w) := by
  refine ⟨S,inferInstance,(fun _ => z),Subtype.val,(fun i => w i),
    (fun i => ⟨hz,h _ i.property⟩),?_⟩
  funext f
  exact (S.sum_attach (fun x => w x * gap z x f)).symm

private theorem split (S : Finset ℝ) (w : ℝ → ℝ) (hz : z ≤ b)
    (hS : ∀ x ∈ S, z ≤ x) (hb : ∀ x ∈ S, x < b) :
    ∃ a v, a ≤ b ∧ Earlier a (combination z S v) ∧
      combination z (insert b S) w = extend (combination z S v) (w b) a b := by
  have h₀ : b ∉ S := fun h => (hb _ h).false
  rcases S.eq_empty_or_nonempty with rfl|hne
  · exact ⟨z,w,hz,earlier_combination _ _ le_rfl (by simp),
      by ext; simp [extend,combination]⟩
  let a := S.max' hne
  have ha : a ∈ S := S.max'_mem hne
  let v := fun x => w x + if a = x then w b else 0
  refine ⟨a,v,(hb _ ha).le,earlier_combination S v (hS _ ha)
    (fun x hx => S.le_max' x hx),?_⟩
  funext f
  simp only [extend,combination,v,Finset.sum_insert h₀,add_mul,Finset.sum_add_distrib,
    ite_mul,zero_mul,Finset.sum_ite_eq,ha,ite_true]
  rw [show gap z b f = gap z a f + gap a b f by unfold gap; ring]
  ring

theorem normal_combination (h : RegularLaw σ) (hm : MeanTest σ) (hl : LimitMixing σ)
    (S : Finset ℝ) (hz : ∀ x ∈ S, z ≤ x) (w : ℝ → ℝ) :
    NormalCharacteristic σ (combination z S w) := by
  induction S using Finset.induction_on_max generalizing w with
  | empty => exact ⟨0,le_rfl,by simp [combination,characteristic]⟩
  | insert b S hb ih =>
    have hS (x) (hx : x ∈ S) := hz x (Finset.mem_insert_of_mem hx)
    obtain ⟨a,v,hab,ha,he⟩ := split S w (hz _ (Finset.mem_insert_self _ _)) hS hb
    rw [he]
    exact (ih hS v).extend h hm hl ha hab _

end
end KPZ.Mixing
