import HigherRealBarSchedule

/-! Explicit inhomogeneous faces of the integral template equation.
The first face omits the first argument, the last omits the last,
and the other faces use contraction in the normalized argument group. -/

noncomputable section
namespace HaefligerThurston.IntegralBar.Tower
open Module Finsupp

variable (D : Tower) {n : ℕ}

theorem faces {P : D.Sequence} (h : D.Equation P n) :
    d (P (n+1)) =
      gen ℤ (D.input (n+1) (n+1) ∘ D.raw (n+1)) -
        (push ((D.step n (n+1)).comp (D.send n (fun i : Fin n => D.raw (n+1) i.succ))) (P n) +
          ∑ a : Fin (n+1), (-1:ℤ)^(a.val+1) •
            push ((D.step n (n+1)).comp (D.send n
              (Fin.contractNth a (·*·) (D.raw (n+1))))) (P n)) := by
  rw [h,defect,map_sub,push_comp,D.input_step,push_gen,d_gen,map_add,map_sum,
    map_add,map_sum,apply_gen,push_comp]
  simp only [map_smul,apply_gen,push_comp]

end HaefligerThurston.IntegralBar.Tower

namespace HaefligerThurston.Evaluation.Slots.Arity.Precision.Level
open Hopf Polynomial WeightedCE.Grading Sharp
attribute [local instance] Slots.coeffRing

variable {P : Precision} (L : P.Level) {ι : Type} [Fintype ι] [DecidableEq ι] {j : ℕ}

def rawTerm (ι : Type) [Fintype ι] [DecidableEq ι] (i : Fin j) :=
  Laurent.pure (S ι j L.s) (P.d : ℤ) (Input.field ι P.pos L.inside i)

lemma rawHomogeneous (ι : Type) [Fintype ι] [DecidableEq ι] (i : Fin j) :
    L.rawTerm ι i ∈ (Laurent.grading (S ι j L.s)).G P.d :=
  ⟨_,rfl⟩

def rawJet (h : P.d < L.N) (i : Fin j) : L.Lie ι j :=
  ⟨L.rawTerm ι i,Submodule.mem_map.mpr ⟨_,
    pure_lower (Int.ofNat_le.mpr L.low) (L.rawHomogeneous ι i),by
      have e := mask_pure (L.N:ℤ) (⟨P.d,_,L.rawHomogeneous ι i⟩ :
        Slot (Laurent.grading (S ι j L.s)))
      exact e.trans (ite_eq_left (Int.ofNat_lt.mpr h))⟩⟩

lemma rawJet_pack (h : P.d < L.N) (i : Fin j) :
    packed ι j L.s L.a L.N (L.rawJet h i) = P.scale (raw ι i) := by
  funext a
  apply (Poly.pack_pure (S ι j L.s) (P.d:ℤ) (Input.field ι P.pos L.inside i) a).trans
  change C (MvPolynomial.C (Input.χ ι P.pos) * MvPolynomial.X ((i,a),(0:ι → ℕ))) *
    X^(P.d:ℤ).toNat =
    X^P.d * (C (MvPolynomial.C (Input.χ ι P.pos)) * C (MvPolynomial.X ((i,a),(0:ι → ℕ))))
  rw [Int.toNat_natCast,map_mul,mul_comm]

theorem input_raw (h : P.d < L.N) (i : Fin j) :
    (L.input ι j (P.tuple j ι i)).log = L.rawJet h i := by
  apply Poly.polynomial_injective (S ι j L.s)
  change Close X L.N (L.pack (L.input ι j (P.tuple j ι i))) (packed ι j L.s L.a L.N (L.rawJet (ι:=ι) h i))
  rw [rawJet_pack]
  exact L.input_spec (raw ι i)

lemma lieSend_eq {r : ℕ} (x : Fin j → Vector ι r) :
    L.lieSend (P.arg (ι:=ι) (r:=r) ∘ x) =
    (sub (ι:=ι) (j:=j) (r:=r) L.s (fun p : Fin j × ι => x p.1 p.2)).lift (S ι j L.s) (S ι r L.s) L.a L.N := by
  apply LieHom.ext
  intro v
  apply Poly.polynomial_injective (S ι r L.s)
  intro i
  exact ((sub (ι:=ι) (j:=j) (r:=r) L.s (P.vars (P.arg (ι:=ι) (r:=r) ∘ x))).lift_spec (S ι j L.s) (S ι r L.s) v i).trans
    (((ext_congr (ι:=ι) (j:=j) (r:=r) L.s (P.vars_close x) (packed ι j L.s L.a L.N v i)).weaken L.high).trans
      ((sub (ι:=ι) (j:=j) (r:=r) L.s (fun p : Fin j × ι => x p.1 p.2)).lift_spec (S ι j L.s) (S ι r L.s) v i).symm)

end HaefligerThurston.Evaluation.Slots.Arity.Precision.Level
