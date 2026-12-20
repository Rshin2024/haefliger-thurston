import HigherRealBarLevel

/-! The homomorphism from normalized arguments to each actual stage.
It sends every argument V to exp(T^D χ V) modulo the stage precision.
The argument and stage precisions need not agree. -/

noncomputable section
namespace HaefligerThurston.Evaluation.Slots.Arity.Precision
open Polynomial Hopf
attribute [local instance] Slots.coeffRing

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j r : ℕ} (P : Precision)

def scale (x : Vector ι j) : Vector ι j :=
  (X^P.d : (A ι j)[X]) • (cut ι j P.pos • x)

lemma scale_combine (x y : Vector ι j) :
    P.scale (combine (ι:=ι) (r:=j) P.pos P.d P.H x y) =
    merge (Poly.poly (D ι j)) 1 (terms P.H) (P.scale x) (P.scale y) :=
  insert_scale ((Poly.flat (D ι j)).pow P.d) _ _ _ _

lemma scale_close {x y : Vector ι j} (h : Close X P.H x y) :
    Close X P.H (P.scale x) (P.scale y) := fun i =>
  (Cong.refl X P.H ((X : (A ι j)[X])^P.d)).mul ((Cong.refl _ _ _).mul (h i))

lemma scale_change (x : Fin j → P.Arg ι r) (v : Vector ι j) :
    (φ x).hom ∘ P.scale v = P.scale ((φ x).hom ∘ v) := by
  funext i
  simp only [Function.comp_apply,scale,Pi.smul_apply,smul_eq_mul,map_mul,map_pow,φ_X,φ_cut]

namespace Level
variable {P} (L : P.Level)

lemma realize (x : Vector ι j) :
    ∃ v : L.G ι j, Close X L.N (L.pack v) (P.scale x) := by
  have hc : cut ι j P.pos ∈ Ideal.map C (I ι j L.s) :=
    Ideal.mem_map_of_mem C (Ideal.mem_map_of_mem MvPolynomial.C (Input.support ι P.pos L.inside))
  have hm (n : ℕ) : (fun i => ((P.scale x) i).coeff n) ∈ Jets.fields ι (I ι j L.s) := by
    intro i
    apply Ideal.mem_map_C_iff.mp _ n
    change (X:(A ι j)[X])^P.d * (cut ι j P.pos * x i) ∈ Ideal.map C (I ι j L.s)
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hc)
  have hl (i : ι) : X^L.a ∣ (P.scale x) i :=
    dvd_mul_of_dvd_left (pow_dvd_pow X L.low) _
  obtain ⟨w,hw⟩ := Poly.realize (S ι j L.s) L.a L.N (P.scale x) hm hl
  exact ⟨⟨w⟩,hw⟩

def entry (x : P.Arg ι j) : L.G ι j := (L.realize (P.pick x)).choose

lemma entry_spec (x : Vector ι j) : Close X L.N (L.pack (L.entry (P.arg x))) (P.scale x) :=
  fun i => ((L.realize (P.pick (P.arg x))).choose_spec i).trans
    ((P.scale_close (P.pick_arg x) i).weaken L.high)

lemma entry_mul (x y : P.Arg ι j) : L.entry (x*y) = L.entry x * L.entry y := by
  rw [←P.arg_pick x,←P.arg_pick y,arg_mul]
  apply L.ext
  intro i
  apply (L.entry_spec _ i).trans
  rw [P.scale_combine]
  exact (Close.merge (Poly.flat (D ι j)) 1 (L.entry_spec _) (L.entry_spec _) (terms P.H) i).symm.trans
    (L.pack_product _ _ i).symm

def input (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) : P.Arg ι j →* L.G ι j :=
  MonoidHom.mk' L.entry L.entry_mul

lemma input_spec (x : Vector ι j) :
    Close X L.N (L.pack (L.input ι j (P.arg x))) (P.scale x) := L.entry_spec _

lemma input_natural (x : Fin j → P.Arg ι r) :
    (L.send x).comp (L.input ι j) = (L.input ι r).comp (replace x) := by
  apply MonoidHom.ext
  intro v
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,←P.arg_pick v]
  have e : replace x (P.arg (P.pick v)) = P.arg ((φ x).hom ∘ P.pick v) := replace_arg _ _
  rw [e]
  apply L.ext
  intro i
  apply (L.spec x _ i).trans
  apply (φ_cong x (L.input_spec _ i)).trans
  rw [←Function.comp_apply (f:=(φ x).hom),P.scale_change]
  exact (L.input_spec _ i).symm

lemma Later.input_step {L M : P.Level} (h : L.Later M)
    (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) :
    (h.step ι j).comp (L.input ι j) = M.input ι j := by
  apply MonoidHom.ext
  intro v
  rw [MonoidHom.comp_apply,←P.arg_pick v]
  apply M.ext
  intro i
  exact (h.spec _ i).trans (((L.input_spec _ i).weaken h.upper).trans (M.input_spec _ i).symm)

end Level
end HaefligerThurston.Evaluation.Slots.Arity.Precision
