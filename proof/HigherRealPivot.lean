import HigherRealNormal

/-!
# Deleting the discarded variables in a split polynomial embedding

Upper variables may be moved into the inert scalar ring. Right
multiplication by a coordinate is the only operation that the given
retraction has to respect. It does not need to respect any Lie action.
-/

noncomputable section
namespace HaefligerThurston.HigherReal
open MvPolynomial HaefligerThurston.Rank

variable {R J S : Type} [DecidableEq R] [DecidableEq J]
    [CommRing S] {r i k : ℕ}

abbrev FullLabel (J : Type) (i k : ℕ) := Label J (Fin i) (Fin k)

abbrev fullShape (J : Type) (i k : ℕ) :=
  profile (id : FullLabel J i k → FullLabel J i k)

abbrev Full (R J S : Type) [CommRing S] (i k : ℕ) := Poly (FullLabel J i k) R S

def coordinate (b : J) : FullLabel J i k := .inl (.inl b)

variable (q : Pivot R J r)

abbrev Small (q : Pivot R J r) (S : Type) [CommRing S] (i k : ℕ) :=
  Poly (Weyl.Labels q i k) (Weyl.Lower q) (Full R J S i k)

def down : FullLabel J i k → Option (Weyl.Labels q i k)
  | .inl (.inl b) => if h : ∀ a, q.col a ≠ b then some (.inl (.inl ⟨b,h⟩)) else none
  | .inl (.inr j) => some (.inl (.inr j))
  | .inr t => some (.inr t)

def up : Weyl.Labels q i k → FullLabel J i k
  | .inl (.inl b) => .inl (.inl b.val)
  | .inl (.inr j) => .inl (.inr j)
  | .inr t => .inr t

omit [DecidableEq R] in
lemma down_up (l : Weyl.Labels q i k) : down q (up q l) = some l := by
  rcases l with ((b|j)|t)
  · simp [up,down,b.property]
  · rfl
  · rfl

omit [DecidableEq R] in
lemma label_cases (l : FullLabel J i k) :
    (∃ b : Fin r, l = coordinate (q.col b)) ∨
      (∃ t : Weyl.Labels q i k, l = up q t) := by
  rcases l with ((b|j)|t)
  · by_cases h : ∀ a, q.col a ≠ b
    · exact Or.inr ⟨.inl (.inl ⟨b,h⟩),rfl⟩
    · push Not at h
      obtain ⟨a,rfl⟩ := h
      exact Or.inl ⟨a,rfl⟩
  · exact Or.inr ⟨.inl (.inr j),rfl⟩
  · exact Or.inr ⟨.inr t,rfl⟩

def place (x : FullLabel J i k × R) : Small q S i k :=
  if hr : ∀ a, q.row a ≠ x.2 then
    match down q x.1 with
    | none => 0
    | some l => X (l,⟨x.2,hr⟩)
  else C (X x)

def project : Full R J S i k →+* Small q S i k :=
  eval₂Hom (C.comp C) (place q)

def restore : Small q S i k →+* Full R J S i k :=
  eval (fun x => X (up q x.1,x.2.val))

lemma project_C (a : S) :
    project q (C a : Full R J S i k) = C (C a) := by
  rw [project,eval₂Hom_C];rfl

lemma project_upper (l : FullLabel J i k) (a : Fin r) :
    project q (X (l,q.row a) : Full R J S i k) = C (X (l,q.row a)) := by
  rw [project,eval₂Hom_X']
  simp [place]

lemma project_lower (l : Weyl.Labels q i k) (a : Weyl.Lower q) :
    project q (X (up q l,a.val) : Full R J S i k) = X (l,a) := by
  rw [project,eval₂Hom_X']
  simp [place,a.property,down_up]

lemma project_corner (b : Fin r) (a : Weyl.Lower q) :
    project q (X (coordinate (q.col b),a.val) : Full R J S i k) = 0 := by
  rw [project,eval₂Hom_X']
  simp [place,a.property,coordinate,down]

lemma restore_X (x : FullLabel J i k × R) :
    restore q (project q (X x : Full R J S i k)) = X x ∨
      ∃ (a : Weyl.Lower q) (b : Fin r), x = (coordinate (q.col b),a.val) := by
  obtain ⟨l,t⟩ := x
  by_cases h : ∀ a, q.row a ≠ t
  · let a : Weyl.Lower q := ⟨t,h⟩
    rcases label_cases q l with ⟨b,rfl⟩|⟨d,rfl⟩
    · exact Or.inr ⟨a,b,rfl⟩
    · left
      change restore q (project q (X (up q d,a.val) : Full R J S i k)) = _
      rw [project_lower,restore,eval_X]
  · push Not at h
    obtain ⟨a,rfl⟩ := h
    left
    rw [project_upper,restore,eval_C]

variable [Algebra ℝ S]

lemma project_real (x : ℝ) :
    project q (algebraMap ℝ (Full R J S i k) x) =
      algebraMap ℝ (Small q S i k) x := by
  rw [IsScalarTower.algebraMap_apply ℝ S (Full R J S i k),
    IsScalarTower.algebraMap_apply ℝ (Full R J S i k) (Small q S i k),
    IsScalarTower.algebraMap_apply ℝ S (Full R J S i k)]
  exact project_C q _

def projectLinear : Full R J S i k →ₗ[ℝ] Small q S i k where
  toFun := project q
  map_add' := map_add _
  map_smul' a x := by rw [Algebra.smul_def,map_mul,project_real,RingHom.id_apply,Algebra.smul_def]

variable [Fintype R] [Fintype J] {A M : Type} [CommRing A] [AddCommGroup M] [Module ℝ M] (W : Weyl R J A M)

/-- The retraction criterion for the kernel, proved before saturation. -/
lemma recover_difference (recover : Full R J S i k →ₗ[ℝ] M)
    (right : ∀ t b f, recover (f * X (coordinate b,t)) = W.φ (W.y t b) (recover f))
    (f g : Full R J S i k) :
    recover (g * (f - restore q (project q f))) ∈ discarded (W.C q) := by
  induction f using MvPolynomial.induction_on generalizing g with
  | C s => simp [project_C,restore]
  | add f h hf hh =>
    rw [map_add,map_add,add_sub_add_comm,mul_add,map_add]
    exact Submodule.add_mem _ (hf g) (hh g)
  | mul_X f x hf =>
    rcases restore_X (S:=S) q x with h|⟨a,b,rfl⟩
    · rw [map_mul (project q),map_mul (restore q),h,←sub_mul,mul_comm _ (X x),←mul_assoc]
      exact hf (g * X x)
    · rw [map_mul (project q),project_corner,mul_zero,map_zero,sub_zero,←mul_assoc,right]
      exact coord_discarded (W.C q) a b _

lemma detect (symbol : M →ₗ[ℝ] Full R J S i k) (recover : Full R J S i k →ₗ[ℝ] M)
    (left : ∀ v, recover (symbol v) = v)
    (right : ∀ t b f, recover (f * X (coordinate b,t)) = W.φ (W.y t b) (recover f))
    (v : M) (hv : project q (symbol v) = 0) : v ∈ discarded (W.C q) := by
  have h := recover_difference q W recover right (symbol v) 1
  rw [hv,map_zero,sub_zero,one_mul,left] at h
  exact h

end HaefligerThurston.HigherReal
