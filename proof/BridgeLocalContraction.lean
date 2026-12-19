import BridgeConeHomotopy

/-! A degree-one integral contraction of the local mapping cone. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor
variable {G I J : Type} [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G}

variable {w : Col (Option I) G} {v : Normal G}

variable {a : Mark X} (A : Contraction a)


theorem H_contract (w : Col (Option I) G) :
    (coneMatrix a).d (H A w) + H A ((coneMatrix a).d w) = w :=
  Bridge.split (f:=((coneMatrix a).d.comp (H A) + (H A).comp (coneMatrix a).d))
    (g:=AddMonoidHom.id _) (H_ground_d A) (H_up_d A) w

lemma H_ground_gr (e : v ∈ level G n) :
    H A (ground I v) ∈ graded (shape G) (rank h) (n+1) := by
  rw [H_ground]
  apply AddSubgroup.add_mem
  · exact ground_grade h (cone_supported (Set.mem_univ _) e)
  · cases n with
    | zero => exact AddSubgroup.zsmul_mem _ (suspend_grade a.base_gr) _
    | succ n => rw [supported_eps e,zero_smul];exact AddSubgroup.zero_mem _

lemma H_up_gr (e : x ∈ graded (shape G) h n) :
    H A (suspend x) ∈ graded (shape G) (rank h) (n+2) := by
  rw [H_up]
  exact AddSubgroup.sub_mem _
    (ground_grade h (cone_supported (Set.mem_univ _) (ψ_grade X (A.degree e))))
    (suspend_grade (A.degree e))

theorem H_grade (e : w ∈ graded (shape G) (rank h) n) :
    H A w ∈ graded (shape G) (rank h) (n+1) := by
  apply column_mem
  intro i hi
  obtain ⟨t,z⟩ := degree_entry e i hi
  cases i with
  | none =>
    rw [rank,Nat.sub_zero] at z
    exact H_ground_gr A z
  | some i =>
    rw [rank] at t z
    rw [←suspend_val,show n+1=n-1+2 by omega]
    exact H_up_gr A (single_degree _ _ (by omega) z)

end HaefligerThurston.Wall.Tuples.Bridge
