import EvaluationFamily
/-!
# The uniform coefficient ring

Congruence in this ring retains its analytic meaning: a quotient witnessing
divisibility by the time parameter satisfies the same finite-loss bounds
uniformly on all normalized inputs. Positive time is not a unit here.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth
open Width (Param)
variable {ι J : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma WidthBound {b : ℕ} {a : Width.Family ι} (h : Width.Bound b a) :
    ∃ c, Cheap c ∧ ∀ p : Param, ∀ x ∈ box ι, |value x (a p)| ≤ c p := by
  obtain ⟨C,hC,ha⟩ := h _ (isCompact_closedBall 0 2)
  refine ⟨_,Cheap.monomial hC b,fun p x hx => ?_⟩
  rw [inv_pow, ←div_eq_mul_inv, le_div_iff₀ (pow_pos p.property.1 _)]
  exact ha p x hx

lemma growth_estimate {b : ℕ} {a : Width.Family ι} (h : Width.Growth b a) (r : ℕ) :
    ∃ c, Cheap c ∧ ∀ p : Param, On 1 r 0 (c p) (a p) := by
  induction r generalizing a b with
  | zero =>
    obtain ⟨c,hc,e⟩ := WidthBound (h 0 : Width.Bound b a)
    refine ⟨_,hc,fun p x hx l hl => ?_⟩
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l; simpa using e p x hx
  | succ r ih =>
    obtain ⟨c,hc,e⟩ := WidthBound (h 0 : Width.Bound b a)
    choose g hg eg using fun i => ih (h.next i)
    refine ⟨_, hc.add (Cheap.sum (s:=Finset.univ) (fun i _ => hg i)), fun p x hx l hl => ?_⟩
    rw [one_pow, mul_one]
    cases l with
    | nil => exact (e p x hx).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hg j).nn p))
    | cons i l =>
      rw [jet_cons]
      have ht := eg i p x hx l (by simpa using hl)
      rw [one_pow, mul_one] at ht
      exact ht.trans ((Finset.single_le_sum (f:=fun i => g i p) (fun j _ => (hg j).nn p)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (hc.nn p)))

lemma Tame.width (J : Type) (a : Width.Ring ι) :
    Tame (fun p : Data ι J => a.val p.β) := by
  obtain ⟨_,h⟩ := a.property
  refine ⟨0,_,Cheap.const le_rfl,?_⟩
  intro r m _ _
  obtain ⟨c,hc,e⟩ := growth_estimate h r
  refine ⟨_,hc, fun p H ht x hx l hl => ?_⟩
  have he := e p.β x hx l hl
  rw [one_pow, mul_one] at he
  exact he.trans (le_mul_of_one_le_right (hc.nn _) (one_le_pow₀ ht.large))

def ring (ι J : Type) [Fintype ι] [DecidableEq ι] : Subalgebra ℚ (Fam ι J) where
  carrier := {f | Tame f}
  add_mem' := fun hf hg => Tame.add hf hg
  mul_mem' := fun hf hg => Tame.mul hf hg
  algebraMap_mem' q := Tame.width J (algebraMap ℚ (Width.Ring ι) q)

abbrev R (ι J : Type) [Fintype ι] [DecidableEq ι] := ↥(ring ι J)

def full (ι J : Type) [Fintype ι] [DecidableEq ι] := Jets.family (Data ι J) (Smooth.chart ι)
def deriv (J : Type) (i : ι) : Derivation ℚ (R ι J) (R ι J) :=
  let F : R ι J →ₗ[ℚ] R ι J := {
    toFun f := ⟨(full ι J).d i f.val, Tame.deriv f.property i⟩
    map_add' u v := Subtype.ext (map_add ((full ι J).d i) u.val v.val)
    map_smul' q f := Subtype.ext (map_smul ((full ι J).d i).toLinearMap q f.val) }
  Derivation.mk' (R:=ℚ) (A:=R ι J) (M:=R ι J) F (fun f g =>
    Subtype.ext (Derivation.leibniz ((full ι J).d i) f.val g.val))

def chart (ι J : Type) [Fintype ι] [DecidableEq ι] : Chart ι (R ι J) where
  d := deriv J
  coord i := ⟨(full ι J).coord i,Tame.width J ((Width.chart ι).coord i)⟩
  commute i j u := Subtype.ext ((full ι J).commute i j u.val)
  onCoord i j := by
    apply Subtype.ext
    change (full ι J).d i ((full ι J).coord j) = _
    rw [(full ι J).onCoord]; split <;> rfl

def time (ι J : Type) [Fintype ι] [DecidableEq ι] : R ι J :=
  ⟨_, Tame.time ι J⟩
def input (ι : Type) [Fintype ι] [DecidableEq ι] (j : J) : R ι J :=
  ⟨_, Tame.input ι j⟩

lemma time_flat (ι J : Type) [Fintype ι] [DecidableEq ι] : Flat (chart ι J) (time ι J) := by
  intro i; apply Subtype.ext; funext p
  exact K_flat p.t.val i

def atData (p : Data ι J) : DiffMap (chart ι J) (Smooth.chart ι) where
  hom := (Pi.evalRingHom _ p).comp (ring ι J).val.toRingHom
  d _ _ := rfl
  coord _ := rfl

def fromWidth (ι J : Type) [Fintype ι] [DecidableEq ι] :
    DiffMap (Width.chart ι) (chart ι J) where
  hom := {
    toFun := fun a => ⟨_, Tame.width J a⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl }
  d _ _ := rfl
  coord _ := rfl

lemma time_regular (ι J : Type) [Fintype ι] [DecidableEq ι] :
    IsLeftRegular (time ι J) := by
  intro a b he
  apply Subtype.ext; funext p
  apply Subtype.ext; funext x
  have h := congrArg (fun f : R ι J => value x (f.val p)) he
  exact mul_left_cancel₀ p.t.property.1.ne' h

theorem actual_substitution {J' : Type} (p : Data ι J) (V : J' → R ι J) :
    (atData p).hom.comp (substitute (fromWidth ι J) V).hom =
      (evaluate p.β ((atData p).hom ∘ V)).hom := by
  rw [chain]
  rfl

end HaefligerThurston.Evaluation
