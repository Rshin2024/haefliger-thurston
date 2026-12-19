import WidthJet

/-!
# Substitution of actual smooth fields into the jet algebra

The target chart can also be another jet algebra. Thus the same construction
handles formal substitution and evaluation. The chain rule below is an equality
of ring maps, including every mixed derivative of every substituted variable.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Jets MvPolynomial

variable {ι J A B H : Type} [DecidableEq ι] [CommRing A] [CommRing B] [CommRing H]
  [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ H]

def partials (C : Chart ι A) : List ι → A → A
  | [], f => f
  | i :: l, f => C.d i (partials C l f)

lemma partials_comm (C : Chart ι A) (i : ι) (l : List ι) (f : A) :
    partials C l (C.d i f) = C.d i (partials C l f) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [partials, ih, C.commute, partials]

lemma partials_append (C : Chart ι A) (l m : List ι) (f : A) :
    partials C (l ++ m) f = partials C l (partials C m f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append, partials, ih, partials]

def directions (α : ι → ℕ) (l : List ι) := l.flatMap (fun i => List.replicate (α i) i)

lemma directions_omit (α : ι → ℕ) (i : ι) (l : List ι) (h : i ∉ l) :
    directions (α + Pi.single i 1) l = directions α l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at h
    have eq (a : ι → ℕ) : directions a (j::l) = List.replicate (a j) j ++ directions a l := rfl
    rw [eq, eq, Pi.add_apply, Pi.single_apply, ite_eq_right (Ne.symm h.1), add_zero, ih h.2]

lemma directions_step (C : Chart ι A) (α : ι → ℕ) (i : ι) (l : List ι)
    (hl : l.Nodup) (h : i ∈ l) (f : A) :
    partials C (directions (α + Pi.single i 1) l) f =
      C.d i (partials C (directions α l) f) := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.mem_cons] at h
    have eq (a : ι → ℕ) : directions a (j::l) = List.replicate (a j) j ++ directions a l := rfl
    rw [eq,eq,Pi.add_apply]
    by_cases e : j=i
    · subst j
      rw [Pi.single_eq_same, List.replicate_succ, List.cons_append, partials,
        directions_omit α i l hl.1]
    · rw [Pi.single_apply, ite_eq_right e, add_zero, partials_append, ih hl.2 (h.resolve_left (Ne.symm e)),
        partials_comm, partials_append]

/-- A ring map preserving the distinguished commuting derivations and coordinates. -/
structure DiffMap (C : Chart ι A) (D : Chart ι B) where
  hom : A →+* B
  d : ∀ i f, hom (C.d i f) = D.d i (hom f)
  coord : ∀ i, hom (C.coord i) = D.coord i

variable {C₀ : Chart ι A} {D : Chart ι B} {E : Chart ι H}

def DiffMap.comp (g : DiffMap D E) (f : DiffMap C₀ D) : DiffMap C₀ E where
  hom := g.hom.comp f.hom
  d i a := by simp only [RingHom.comp_apply, f.d, g.d]
  coord i := by simp only [RingHom.comp_apply, f.coord, g.coord]

lemma DiffMap.partials (f : DiffMap C₀ D) (l : List ι) (a : A) :
    f.hom (Evaluation.partials C₀ l a) = Evaluation.partials D l (f.hom a) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [Evaluation.partials, f.d, ih, Evaluation.partials]

variable [Fintype ι]

def multi (C : Chart ι A) (α : ι → ℕ) := partials C (directions α Finset.univ.toList)

lemma multi_step (C : Chart ι A) (α : ι → ℕ) (i : ι) (f : A) :
    multi C (α + Pi.single i 1) f = C.d i (multi C α f) :=
  directions_step C α i _ (Finset.nodup_toList _) (by simp) f

@[simp] lemma multi_zero (C : Chart ι A) (f : A) : multi C 0 f = f := by
  have e (l : List ι) : directions 0 l = [] := by
    induction l with
    | nil => rfl
    | cons i l ih => exact ih
  rw [multi, e, partials]

def substitute (φ : DiffMap C₀ D) (v : J → B) : DiffMap (Jets.chart C₀ J) D where
  hom := eval₂Hom φ.hom (fun p : Variables ι J => multi D p.2 (v p.1))
  d i p := by
    change eval₂Hom _ _ (extend (C₀.d i) (shift i) p) = _
    induction p using MvPolynomial.induction_on with
    | C a => rw [extend_C, eval₂Hom_C, eval₂Hom_C, φ.d]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
    | mul_X p j hp =>
      simp only [Derivation.leibniz, smul_eq_mul, extend_X, map_add, map_mul, hp,
        eval₂Hom_X', shift, multi_step]
  coord i := (eval₂Hom_C _ _ _).trans (φ.coord i)

@[simp] lemma substitute_C (φ : DiffMap C₀ D) (v : J → B) (a : A) :
    (substitute φ v).hom (C a) = φ.hom a := eval₂Hom_C _ _ _

@[simp] lemma substitute_X (φ : DiffMap C₀ D) (v : J → B) (j : Variables ι J) :
    (substitute φ v).hom (X j) = multi D j.2 (v j.1) := eval₂Hom_X' _ _ _

lemma chain (φ : DiffMap C₀ D) (ψ : DiffMap D E) (v : J → B) :
    ψ.hom.comp (substitute φ v).hom = (substitute (ψ.comp φ) (ψ.hom ∘ v)).hom := by
  apply MvPolynomial.ringHom_ext
  · intro a; rw [RingHom.comp_apply, substitute_C, substitute_C]; rfl
  · intro j; rw [RingHom.comp_apply, substitute_X, substitute_X]; exact ψ.partials _ _

lemma support (φ : DiffMap C₀ D) (v : J → B) {I : Ideal A} {K : Ideal B}
    (h : ∀ a ∈ I, φ.hom a ∈ K) {p : MvPolynomial (Variables ι J) A}
    (hp : p ∈ lifted I (Variables ι J)) : (substitute φ v).hom p ∈ K := by
  induction hp using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨a,ha,rfl⟩ := e
    rw [substitute_C]; exact h a ha
  | zero => rw [map_zero]; exact K.zero_mem
  | add _ _ _ _ hu hw => rw [map_add];exact K.add_mem hu hw
  | smul a p _ hp => rw [smul_eq_mul, map_mul];exact K.mul_mem_left _ hp

lemma DiffMap.action (φ : DiffMap C₀ D) (U : ι → A) (a : A) :
    φ.hom (act C₀ U a) = act D (φ.hom ∘ U) (φ.hom a) := by
  simp only [act, map_sum, map_mul, φ.d, Function.comp_apply]

lemma DiffMap.bracket (φ : DiffMap C₀ D) (U V : ι → A) :
    φ.hom ∘ vfBracket C₀ U V = vfBracket D (φ.hom ∘ U) (φ.hom ∘ V) := by
  funext i; simp only [Function.comp_apply, vfBracket, map_sub, φ.action]

def specialize (ι : Type) [Fintype ι] [DecidableEq ι] (p : Width.Param) :
    DiffMap (Width.chart ι) (Smooth.chart ι) where
  hom := (Pi.evalRingHom _ p).comp (Width.moderate ι).val.toRingHom
  d _ _ := rfl
  coord _ := rfl

def evaluate (p : Width.Param) (v : J → Smooth.Fun ι) := substitute (specialize ι p) v

theorem evaluate_support (p : Width.Param) (v : J → Smooth.Fun ι) (s : ℝ)
    {f : MvPolynomial (Variables ι J) (Width.Ring ι)}
    (h : f ∈ lifted (A:=Width.Ring ι) (Width.ideal ι s) (Variables ι J)) :
    (evaluate p v).hom f ∈ Smooth.ideal ι (1+s*p.val) :=
  support (specialize ι p) v (I:=Width.ideal ι s) (K:=Smooth.ideal ι (1+s*p.val)) (fun _ ha => ha p) h

end HaefligerThurston.Evaluation
