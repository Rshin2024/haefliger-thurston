import TransportCore.PlaceAWCombine

/-!
# Binary detection under the lower homology hypothesis

No torsion restriction enters the argument. The left and right models
can differ. Only the left factor uses lower-degree acyclicity.
-/

noncomputable section
namespace FiniteOrderTools.Placement.Linear
open Refinement Model Assembly

structure Binary (M N L : Model) where
  mix : Pairing M N L
  first : Model.Map L M
  second : Model.Map L N
  reconstruct : ∀ {n} (x : L.obj n), mix.pair (first.f x) (second.f x) = x

namespace Binary

variable {M N L : Model} {n p : ℕ} (F : Binary M N L)

def left : Model.Map L L where
  f x := F.mix.pair (F.first.f x) (N.base _)
  based n := by rw [F.first.based,F.mix.based]
  pull x v := by rw [F.mix.natural,F.first.pull,N.base_pull]

def right : Model.Map L L where
  f x := F.mix.pair (M.base _) (F.second.f x)
  based n := by rw [F.second.based,F.mix.based]
  pull x v := by rw [F.mix.natural,F.second.pull,M.base_pull]

def fill : L.A →+ L.A :=
  Model.extend (fun _ x => F.mix.trace (F.first.f x) (F.second.f x))

lemma fill_gen (x : L.obj n) :
    F.fill (gen x) = F.mix.trace (F.first.f x) (F.second.f x) := extend_gen _ x

lemma fill_grade {z : L.A} (h : z ∈ L.block n) : F.fill z ∈ L.grade (n+1) := by
  apply map_of_span _ h
  rintro _ ⟨x,rfl⟩
  rw [F.fill_gen]
  exact F.mix.trace_grade _ _

lemma generator (low : Basis.AcyclicBelow M.complex (n+1)) (x : L.obj (n+1)) :
    L.d (F.fill (gen x)) + F.fill (L.d (gen x)) =
      L.clean (gen x) - F.left.linear (L.clean (gen x)) - F.right.linear (L.clean (gen x)) := by
  rw [F.fill_gen,d_succ,map_sum,clean_gen,Map.linear_red,Map.linear_red]
  simp only [map_zsmul,F.fill_gen,F.first.pull,F.second.pull]
  rw [F.mix.trace_succ low,Pairing.mixed,F.reconstruct]
  rfl

theorem formula (low : Basis.AcyclicBelow M.complex (n+1))
    {z : L.A} (hz : z ∈ L.grade (n+1)) :
    L.d (F.fill z) + F.fill (L.d z) = z - F.left.linear z - F.right.linear z := by
  have e : L.d (F.fill z) + F.fill (L.d z) =
      L.clean z - F.left.linear (L.clean z) - F.right.linear (L.clean z) := by
    apply eq_of_span (f:=L.d.comp F.fill + F.fill.comp L.d)
      (g:=L.clean - F.left.linear.comp L.clean - F.right.linear.comp L.clean) _
      (L.grade_le _ hz)
    rintro _ ⟨x,rfl⟩
    exact F.generator low x
  rwa [clean_grade hz] at e

theorem split (low : Basis.AcyclicBelow M.complex (n+1)) (z : L.complex.H (n+1)) :
    F.left.chain.map _ z + F.right.chain.map _ z = z := by
  obtain ⟨u,rfl⟩ := L.complex.cls_surj _ z
  have hz : u.val ∈ L.grade (n+1) := u.property.1
  have hd : L.d u.val = 0 := u.property.2
  have he := F.formula low hz
  rw [hd,map_zero,add_zero] at he
  rw [ChainMap.map_cls,ChainMap.map_cls,← map_add,eq_comm,Complex.cls_eq]
  refine ⟨_,F.fill_grade (L.grade_le _ hz),?_⟩
  change L.d (F.fill u.val) = u.val - (F.left.linear u.val + F.right.linear u.val)
  rwa [← sub_sub]

theorem detect {I : Type} (C : Masks L.complex I)
    (B : Set I → Binary M N L) (low : Basis.AcyclicBelow M.complex (n+1))
    (hl : ∀ S, (B S).left.chain = C.cut S) (hr : ∀ S, (B S).right.chain = C.cut Sᶜ) :
    C.Detect (n+1) := by
  intro S z hz hw
  have e := (B S).split low z
  rw [hl,hr,hz,hw,add_zero] at e
  exact e.symm

end Binary
end FiniteOrderTools.Placement.Linear
