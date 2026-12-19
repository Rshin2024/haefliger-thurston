import InterpLiftBase
import InterpRemove

/-! Lift each of the three specialized instances into the family with
one more moving parameter. The reduced algebra is a pullback of the
image under specialization. -/

noncomputable section
namespace HaefligerThurston.Interpolation
open MvPolynomial
variable {k J n Γ J' : Type} [Field k] [Fintype n] [DecidableEq n]
    [Fintype J] [DecidableEq J]

def destination (k : Type) [Field k] (j : J) (o : Option (Option (Other j))) : MvPolynomial J k :=
  match o with
  | none => 0
  | some i => point k (i.map Subtype.val)

lemma split_sum {M : Type} [AddCommMonoid M] (f : Option J → M) (j : J) :
    (∑ i, f i) = (∑ t : Option (Other j), f (t.map Subtype.val)) + f (some j) := by
  rw [Fintype.sum_option, Fintype.sum_option]
  have he := Fintype.sum_equiv (Equiv.optionSubtypeNe j)
    (fun t => f (some ((Equiv.optionSubtypeNe j) t))) (fun i => f (some i)) (fun t => rfl)
  rw [←he, Fintype.sum_option]
  change f none + (f (some j) + ∑ i : Other j, f (some i.val)) =
    f none + (∑ i : Other j, f (some i.val)) + f (some j)
  abel

omit [Fintype J] [DecidableEq J] in
lemma map_constant_smul (f : MvPolynomial J k →ₐ[k] MvPolynomial J' k)
    (r : MvPolynomial J k) (x : Matrix n n k) :
    f.mapMatrix (r • constantMatrix J x) = f r • constantMatrix J' x := by
  ext i j
  simp only [AlgHom.mapMatrix_apply,constantMatrix, Matrix.map_apply,Matrix.smul_apply,
    smul_eq_mul,map_mul, Algebra.ofId_apply,AlgHom.commutes]

omit [Fintype J] in
lemma unchanged (j : J) (u : MvPolynomial J k) (i : Option (Other j)) :
    specialize j u (point k (i.map Subtype.val)) = point k (i.map Subtype.val) := by
  cases i with
  | none => simp [point]
  | some i => simp [point,specialize,Function.update_of_ne i.property]

omit [Fintype J] [DecidableEq J] in
lemma rename_point (f : J → J') (t : Option J) :
    rename (R:=k) f (point k t) = point k (t.map f) := by
  cases t <;> simp [point]

omit [DecidableEq J] in
lemma mapped_current (g : Γ → Option J → Matrix n n k) (x : Γ) (e : ℕ)
    (f : MvPolynomial J k →ₐ[k] MvPolynomial J' k) :
    f.mapMatrix (current g x e) = ∑ j, (f (point k j))^(e+1) • constantMatrix J' (g x j) := by
  simp only [current,lifted,map_sum,map_constant_smul,map_pow]

lemma special_current (g : Γ → Option J → Matrix n n k) (j : J)
    (o : Option (Option (Other j))) (x : Γ) (e : ℕ) :
    (specialize j (destination k j o)).mapMatrix (current g x e) =
    (rename (Subtype.val : Other j → J)).mapMatrix (current (remove g j o) x e) := by
  rw [mapped_current,mapped_current,split_sum _ j]
  have h : specialize j (destination k j o) (point k (some j)) = destination k j o := by
    simp [point,specialize]
  rw [h]
  simp_rw [unchanged,rename_point,remove,map_add,smul_add,Finset.sum_add_distrib]
  congr 1
  cases o with
  | none => simp [destination]
  | some i =>
    simp [destination, apply_ite (constantMatrix J), smul_ite, Finset.sum_ite_eq]

def CanSeparate (g : Γ → Option J → Matrix n n k) (χ : Γ → k) : Prop :=
  ∀ S : Subalgebra k (Matrix n n (MvPolynomial J k) × k),
      ContainsCurrents S (lifted g) χ → ((0 : Matrix n n (MvPolynomial J k)),(1:k)) ∈ S

theorem lift_smaller (g : Γ → Option J → Matrix n n k) (χ : Γ → k)
    (S : Subalgebra k (Matrix n n (MvPolynomial J k) × k))
    (h : ContainsCurrents S (lifted g) χ) (j : J) (o : Option (Option (Other j)))
    (hsmall : CanSeparate (remove g j o) χ) :
    ∃ U : Matrix n n (MvPolynomial J k),
      (U,1) ∈ S ∧ U.map (specialize j (destination k j o)) = 0 := by
  let F := AlgHom.prodMap (AlgHom.mapMatrix (m:=n) (specialize j (destination k j o)))
    (AlgHom.id k k)
  let G := AlgHom.prodMap (AlgHom.mapMatrix (m:=n) (rename (R:=k) (Subtype.val : Other j → J)))
    (AlgHom.id k k)
  let T := (S.map F).comap G
  have ht : ContainsCurrents T (lifted (remove g j o)) χ := by
    intro x e
    apply Subalgebra.mem_map.mpr
    refine ⟨(current g x e,χ x),h x e,?_⟩
    exact Prod.ext (special_current g j o x e) rfl
  have wz := hsmall T ht
  rw [Subalgebra.mem_comap] at wz
  rcases Subalgebra.mem_map.mp wz with ⟨⟨U,u⟩,hu,he⟩
  have v : u = 1 := congrArg Prod.snd he
  subst u
  refine ⟨U,hu,?_⟩
  have eq : (specialize j (destination k j o)).mapMatrix U =
      (rename (R:=k) (Subtype.val : Other j → J)).mapMatrix (0 : Matrix n n _) :=
    congrArg Prod.fst he
  rw [map_zero] at eq
  exact eq

omit [DecidableEq J] in
lemma Static.no_moving {W : Type} [Fintype W] {L : ℕ} [IsEmpty J]
    {g : Γ → Option J → Matrix n n k} {χ : Γ → k} {c : W → k} {w : W → Fin L → Γ}
    (h : Static g χ c w) : CanSeparate g χ := by
  intro S hc
  let G := AlgHom.prodMap (constantMatrix (k:=k) (n:=n) J) (AlgHom.id k k)
  have i : ∀ x, (g x none + block g ∅ x,χ x) ∈ S.comap G := by
    intro x
    rw [Subalgebra.mem_comap]
    change (constantMatrix J (g x none + block g ∅ x),χ x) ∈ S
    have a := hc x 0
    rw [Fintype.sum_option] at a
    simpa [point,lifted,block] using a
  have res := h.anchor ∅ _ i
  rw [Subalgebra.mem_comap] at res
  change (constantMatrix J (0 : Matrix n n k),(1:k)) ∈ S at res
  simpa only [map_zero] using res

end HaefligerThurston.Interpolation
