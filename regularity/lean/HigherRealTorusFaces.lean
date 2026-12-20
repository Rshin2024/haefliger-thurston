import HigherRealTorusPush

/-!
# Evaluated faces of a universal bar template

Each formal face has two evaluations. The current tuple is substituted
first on one side, and the actual face is formed first on the other.
No multiplicativity of the evaluation functions is assumed.
-/

noncomputable section
namespace HaefligerThurston.Prelim
open IntegralBar Homogeneous Refinement.Tuples

variable {G : Type} [Group G] {n p k : ℕ} {D : Tower}
  (P : D.Filled p) {U V : Set G} {R T : Set (G × G)}

def face (a : Option (Fin (n+1))) (v : Vec G (n+1)) : Vec G n :=
  match a with
  | none => fun i => v i.succ
  | some j => mergeAt j v

def named (D : Tower) (a : Option (Fin (n+1))) : D.G n n →* D.G (n+1) (n+1) :=
  (D.step n (n+1)).comp (D.send n (face a (D.raw (n+1))))

def original (D : Tower) (n : ℕ) := D.input n n ∘ D.raw n

abbrev Read (D : Tower) (G : Type) (n : ℕ) := Vec G n → D.G n n → G

def applyList (f : Read D G n) : Chains ℤ G n →+ Chains ℤ G (n+1) :=
  op fun x => paint (f x) (P.chains n)

omit [Group G] in
lemma applyList_gen (f : Read D G n) (x : Vec G n) :
    applyList P f (gen ℤ x) = paint (f x) (P.chains n) := op_gen _ _

structure Tests (f : Read D G (n+1)) (g : Read D G n)
    (U V : Set G) (R T : Set (G × G)) : Prop where
  scope : ∀ x : Vec G (n+1), (∀ i, x i ∈ U) →
    ∀ a ∈ P.lists (n+1), Small V (f x ∘ a.2)
  start : ∀ x : Vec G (n+1), (∀ i, x i ∈ U) →
    Close T x (f x ∘ original D (n+1))
  product : ∀ x : Vec G (n+1), (∀ i, x i ∈ U) →
    ∀ a ∈ P.lists (n+1), ∀ j, Close T (f x ∘ mergeAt j a.2) (mergeAt j (f x ∘ a.2))
  earlier : ∀ x : Vec G (n+1), (∀ i, x i ∈ U) → ∀ s : Option (Fin (n+1)),
    ∀ a ∈ P.lists n, Close T ((f x ∘ named D s) ∘ a.2) (g (face s x) ∘ a.2)
  pair : ∀ x y : Vec G n, (∀ i, (x i,y i) ∈ R) →
    ∀ a ∈ P.lists n, Close T (g x ∘ a.2) (g y ∘ a.2)

variable {P} {f : Read D G (n+1)} {g : Read D G n}

def offset (P : D.Filled p) (f : Read D G (n+1)) (g : Read D G n)
    (x : Vec G (n+1)) (s : Option (Fin (n+1))) :=
  paint (f x) (push (named D s) (P.chains n)) - applyList P g (gen ℤ (face s x))

def remainders (P : D.Filled p) (f : Read D G (n+1)) (g : Read D G n) (x : Vec G (n+1)) :=
  offset P f g x none + ∑ j : Fin (n+1), (-1:ℤ)^(j.val+1) • offset P f g x (some j)

lemma Tests.offset (h : Tests P f g U V R T) {x : Vec G (n+1)}
    (hx : ∀ i, x i ∈ U) (s : Option (Fin (n+1))) :
    Terms (Twin T (n+1)) (P.lists n).length (back G (n+1) (offset P f g x s)) := by
  rw [Prelim.offset,applyList_gen,Tower.Filled.chains,paint_push]
  exact paint_pair _ _ _ (h.earlier x hx s)

lemma Tests.remainders (h : Tests P f g U V R T) {x : Vec G (n+1)}
    (hx : ∀ i, x i ∈ U) :
    Terms (Twin T (n+1)) ((P.lists n).length + (n+1)*(P.lists n).length)
      (back G (n+1) (Prelim.remainders P f g x)) := by
  rw [Prelim.remainders,map_add,map_sum]
  apply (h.offset hx none).add
  have he := sum_terms Finset.univ
    (fun j _ => sign_term (h.offset hx (some j)) (j.val+1))
  rw [Finset.card_univ,Fintype.card_fin] at he
  simp only [map_zsmul]
  exact he

lemma evaluated_faces (hn : n < p) (P : D.Filled p)
    (f : Read D G (n+1)) (g : Read D G n) (x : Vec G (n+1)) :
    gen ℤ x - IntegralBar.d (applyList P f (gen ℤ x)) - applyList P g (IntegralBar.d (gen ℤ x)) =
      (gen ℤ x - gen ℤ (f x ∘ original D (n+1))) +
      (paint (f x) (IntegralBar.d (P.chains (n+1))) -
        IntegralBar.d (paint (f x) (P.chains (n+1)))) +
      remainders P f g x := by
  have he : IntegralBar.d (P.chains (n+1)) =
      gen ℤ (original D (n+1)) - (push (named D none) (P.chains n) +
        ∑ j : Fin (n+1), (-1:ℤ)^(j.val+1) • push (named D (some j)) (P.chains n)) :=
    P.faces hn
  rw [applyList_gen,he,map_sub,paint_gen,map_add,map_sum,d_gen,map_add,map_sum,remainders]
  simp only [offset,face,mergeAt,map_zsmul,smul_sub,Finset.sum_sub_distrib]
  abel

def usage (P : D.Filled p) (n : ℕ) :=
  1 + (P.lists (n+1)).length * (n+2) + ((P.lists n).length + (n+1)*(P.lists n).length)

def Tests.approx (h : Tests P f g U V R T) (hn : n < p) (hk : usage P n ≤ k) :
    Approx n U V R T k where
  now := applyList P f
  prior := applyList P g
  fill x hx := by
    rw [applyList_gen]
    exact (paint_single _ _ (h.scope x hx)).enlarge (by
      have ht := Nat.le_mul_of_pos_right (P.lists (n+1)).length (by omega : 0 < n+2)
      unfold usage at hk;omega)
  residual x hx := by
    rw [evaluated_faces hn,map_add,map_add]
    exact (((Terms.single (h.start x hx).term).add
      (paint_boundary _ _ (h.product x hx))).add (h.remainders hx)).enlarge hk
  paired x y e := by
    rw [map_sub,applyList_gen,applyList_gen]
    exact (paint_pair _ _ _ (h.pair x y e)).enlarge (by unfold usage at hk;omega)

end HaefligerThurston.Prelim
