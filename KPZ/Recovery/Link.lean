module

public import KPZ.Recovery.Offer
public import KPZ.Sharp.Output.Walk

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Penalty Road Local Junction Tests Realize
open scoped Classical
noncomputable section

structure Link (c : Setup) where
  P : ℕ
  T : ℕ
  j : ℤ
  S : Set Vertex
  large : 100000 ≤ T
  cost : Inputs → ℝ
  regular : Regular c.Λ cost
  cheap : ∀ ω, accepts c P T j (cost ω) S (paths (cheapest c P T j S ω)) ω

namespace Link

variable {c : Setup} (l : Link c) {ω η : Inputs} {i k t x y : ℤ}

def block (i : ℤ) : Point := (i*l.T,i*l.j)

def origin (i : ℤ) := c.base (l.block i)

def start (ω : Inputs) (i : ℤ) := c.node l.P (l.block i) ω

def path (ω : Inputs) := paths (cheapest c l.P l.T l.j l.S ω)

def segment (ω : Inputs) (i : ℤ) :=
  (l.path (shift (l.origin i) ω)).map (fun v => v.shift (l.origin i))

def trace (ω : Inputs) (i : ℤ) := l.start ω i :: l.segment ω i

theorem block_add (i k : ℤ) : l.block (i+k) = l.block i + l.block k := by
  ext <;> simp [block,add_mul]

@[simp] theorem block_zero : l.block 0 = 0 := by simp [block]
@[simp] theorem block_one : l.block 1 = finish l.T l.j := by simp [block,finish]

@[simp] theorem origin_zero : l.origin 0 = 0 := by simp [origin]

theorem origin_add (i k : ℤ) : l.origin (i+k) = l.origin i + l.origin k := by
  rw [origin,block_add,Setup.base_add]; rfl

theorem start_add (ω : Inputs) (i k : ℤ) :
    l.start ω (i+k) = (l.start (shift (l.origin k) ω) i).shift (l.origin k) := by
  rw [start,block_add,Setup.node_translate]; rfl

theorem start_here (ω : Inputs) (i : ℤ) :
    l.start ω i = (c.node l.P 0 (shift (l.origin i) ω)).shift (l.origin i) := by
  simpa only [zero_add,start,block_zero] using l.start_add ω 0 i

theorem start_next (ω : Inputs) (i : ℤ) :
    l.start ω (i+1) =
      (c.node l.P (finish l.T l.j) (shift (l.origin i) ω)).shift (l.origin i) := by
  rw [add_comm,l.start_add,start,block_one]

theorem path_walk (ω : Inputs) :
    Walk c.Λ ω.1 (c.node l.P 0 ω) (c.node l.P (finish l.T l.j) ω)
      (walkPay c.Λ ω.1 (c.node l.P 0 ω) (l.path ω)) (l.path ω) :=
  (l.cheap ω).1.1.realize _ _

theorem segment_walk (ω : Inputs) (i : ℤ) :
    ∃ q, Walk c.Λ ω.1 (l.start ω i) (l.start ω (i+1)) q (l.segment ω i) := by
  rw [l.start_next,l.start_here ω i]
  exact ⟨_,Walk.shift (x := l.origin i) (l.path_walk (shift (l.origin i) ω))⟩

theorem trace_eq (ω : Inputs) (i : ℤ) :
    l.trace ω i = (c.node l.P 0 (shift (l.origin i) ω)::l.path (shift (l.origin i) ω)).map
      (fun v => v.shift (l.origin i)) := by rw [trace,l.start_here]; rfl

theorem trace_add (ω : Inputs) (i k : ℤ) :
    l.trace ω (i+k) = (l.trace (shift (l.origin k) ω) i).map (fun v => v.shift (l.origin k)) := by
  simp only [trace_eq,List.map_map,Function.comp_def,Vertex.shift_add,shift_shift,origin_add]

theorem height (ω : Inputs) : StrictMono fun i => (l.start ω i).height := by
  intro i k hik
  apply c.height_lt
  have h₁ := c.node_row l.P (l.block i) ω
  have h₂ := c.node_row l.P (l.block k) ω
  have h₃ := mul_le_mul_of_nonneg_right (show i+1 ≤ k by omega) (Int.natCast_nonneg l.T)
  rw [add_mul,one_mul] at h₃
  simp only [block,abs_le] at h₁ h₂
  unfold start block
  have := l.large
  omega

end Link

end
end KPZ.Recovery
