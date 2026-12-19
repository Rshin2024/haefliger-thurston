import HigherRealTorusStage

/-!
# The normalized argument group on the torus

Use one extra band [d,d+T) as the argument group. Dividing its packed
representatives by X^d leaves T orders of precision for substitution.
In particular the product normalizes without any spatial cutoff.
-/

noncomputable section
namespace HaefligerThurston.TorusJets
open Prefix.Phase Evaluation Hopf Polynomial WeightedCE.Grading
attribute [local instance] coeffRing

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j r t : ℕ}

def raw (ι : Type) [Fintype ι] (a : Fin j) : Vector ι j :=
  fun i => C (MvPolynomial.X ((a,i),(0 : ι → ℕ)))

def letter (b : Frame ι) (a : Fin j) : fields b (Labels ι j) :=
  ⟨fun i => MvPolynomial.X ((a,i),(0 : ι → ℕ)),fun _ => Fixed.var _⟩

namespace Precision
variable (P : Precision) {b : Frame ι}

abbrev Arg (b : Frame ι) (j : ℕ) := P.top.G b j

def token (b : Frame ι) (a : Fin j) : P.top.Lie b j := by
  let z := Loop.pure (closed b (Labels ι j)) P.d (letter b a)
  have hz : z ∈ (weight b (Labels ι j)).G P.d := ⟨_,rfl⟩
  refine ⟨z,Submodule.mem_map.mpr ⟨_,pure_lower (le_refl _) hz,?_⟩⟩
  have he := mask_pure (P.H:ℤ) (⟨P.d,z,hz⟩ : Slot (weight b (Labels ι j)))
  exact he.trans (ite_eq_left (show (P.d:ℤ) < P.H by
    unfold H;have := P.precision;omega))

def tuple (b : Frame ι) (j : ℕ) (a : Fin j) : P.Arg b j := ⟨P.token b a⟩

lemma tuple_spec (a : Fin j) (i : ι) :
    P.top.packed (P.tuple b j a) i = X^P.d * raw ι a i := by
  apply (Encode.pack_pure (closed b (Labels ι j)) (P.d:ℤ) (letter b a) i).trans
  rw [Int.toNat_natCast,mul_comm];rfl

lemma divisible (x : P.Arg b j) (i : ι) : X^P.d ∣ P.top.packed x i :=
  Encode.polynomial_low (closed b _) x.log i

def pick (x : P.Arg b j) : Vector ι j := fun i => (P.divisible x i).choose

lemma scaled (x : P.Arg b j) (i : ι) : P.top.packed x i = X^P.d * P.pick x i :=
  (P.divisible x i).choose_spec

lemma pick_per (x : P.Arg b j) (i : ι) : Per b (P.pick x i) := by
  intro v
  have he : shiftP v.val (P.top.packed x i) = P.top.packed x i := pack_per x.log i v
  rw [P.scaled,map_mul,map_pow,shiftP_X] at he
  exact (isRegular_X_pow P.d).left he

lemma pick_tuple (a : Fin j) : P.pick (P.tuple b j a) = raw ι a := by
  funext i
  exact (isRegular_X_pow P.d).left
    ((P.scaled (P.tuple b j a) i).symm.trans (P.tuple_spec a i))

omit [DecidableEq ι] in
lemma cancel {x y : CoeffAt ι j} (h : Cong X P.H (X^P.d*x) (X^P.d*y)) :
    Cong X P.T x y := by
  obtain ⟨w,hw⟩ := h
  rw [← mul_sub,H,pow_add,mul_assoc] at hw
  exact ⟨w,(isRegular_X_pow _).left hw⟩

def combine (x y : Vector ι j) :=
  merge (PD ι (Labels ι j)) (X^P.d) (Slots.terms P.H) x y

lemma picked_product (x y : P.Arg b j) :
    Close X P.T (P.pick (x*y)) (P.combine (P.pick x) (P.pick y)) := by
  have e := insert_scale ((Poly.flat (D ι (Labels ι j))).pow P.d)
    1 (Slots.terms P.H) (P.pick x) (P.pick y)
  rw [insert_twist,one_smul,one_smul] at e
  have es (v : P.Arg b j) :
      (X^P.d : CoeffAt ι j) • P.pick v = P.top.packed v :=
    funext fun i => (P.scaled v i).symm
  rw [es,es] at e
  intro i
  apply P.cancel
  change Cong X P.H (X^P.d * P.pick (x*y) i)
    (((X^P.d : CoeffAt ι j) • P.combine (P.pick x) (P.pick y)) i)
  rw [← P.scaled,combine,e]
  exact P.top.product x y i

end Precision
end HaefligerThurston.TorusJets
