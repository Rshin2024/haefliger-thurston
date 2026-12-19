import BridgeRead

/-! An explicit comparison with A by coning a generator boundary.
The recursion uses only lower basis heights. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor
variable {G I J : Type} [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G}

variable (X : Matrix (shape G) h)

def approx : ℕ → I → Normal G
  | 0 => fun _ => 0
  | n+1 => fun i => if h i = 0 then 1 else cone 1 (read (approx n) (X.row i))

lemma stable (n : ℕ) {i : I} (u : h i < n) (e : n ≤ m) : approx X m i = approx X n i := by
  induction n generalizing i m with
  | zero => omega
  | succ n ih =>
    obtain _|m := m
    · omega
    simp only [approx]
    split
    · rfl
    · exact congrArg (cone _)
        (read_same (fun j a => ih a (by omega)) (low_mono (by omega : h i ≤ n) (X.small i)))

def entry (i : I) := approx X (h i+1) i
def ψ := read (entry X)

lemma bounded (a : x ∈ low (Normal G) h n) : read (approx X n) x = ψ X x :=
  read_same (fun i u => stable X (h i+1) (Nat.lt_succ_self _) u) a

lemma recipe (i : I) :
    entry X i = if h i=0 then 1 else cone 1 (ψ X (X.row i)) := by
  simp only [entry,approx,bounded X (X.small i)]

lemma approx_gr (n : ℕ) (i : I) : approx X n i ∈ level G (h i) := by
  induction n generalizing i with
  | zero => exact AddSubgroup.zero_mem _
  | succ n ih =>
    simp only [approx]
    split
    · rename_i e
      rw [e];exact (shape G).unit
    · rename_i e
      have t := read_degree ih (X.homogeneous i)
      have c := cone_supported (x:=(1:G)) (Set.mem_univ _) t
      rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr e)] at c

lemma entry_gr (i : I) : entry X i ∈ level G (h i) := approx_gr X _ _

lemma ψ_grade (a : x ∈ graded (shape G) h n) : ψ X x ∈ level G n :=
  read_degree (entry_gr X) a

lemma ψ_act (x : Col I G) (v : Normal G) :
    ψ X (Wall.act v x) = ψ X x*v := read_act _ _ _

lemma ψ_node (i : I) : ψ X (node G i) = entry X i := by rw [ψ,node,read_single,mul_one]

end HaefligerThurston.Wall.Tuples.Bridge
