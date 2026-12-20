import FiniteCritical.HurBasic
import Mathlib.Algebra.Group.TypeTags.Basic

/-! The multiplication on a family of based n-loops is concatenation
in one of the n inner coordinates of the combined (k+n)-loop. -/
noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval
variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y}

variable {n : ℕ} {X : Type} [TopologicalSpace X] {x : X}
abbrev Loops (n : ℕ) (x : X) := GenLoop (Fin n) X x
abbrev base (n : ℕ) (x : X) : Loops n x := GenLoop.const

abbrev GroupAt (k n : ℕ) (x : X) := Additive (HomotopyGroup (Fin k ⊕ Fin n) X x)
abbrev Nested (k n : ℕ) (x : X) := GenLoop (Fin k) (Loops n x) (base n x)
abbrev unite (k n : ℕ) (x : X) :
    Nested k n x ≃ₜ GenLoop (Fin k ⊕ Fin n) X x := GenLoop.genLoopGenLoopEquiv x

def classOf (f : Nested k n x) : GroupAt k n x :=
  Additive.ofMul (Quotient.mk' (unite k n x f))

lemma classOf_eq {f g : Nested k n x} :
    classOf f = classOf g ↔ GenLoop.Homotopic f g := by
  change Quotient.mk' (unite k n x f) = Quotient.mk' (unite k n x g) ↔ _
  have ht : (Quotient.mk' (unite k n x f)) = Quotient.mk' (unite k n x g) ↔
      GenLoop.Homotopic (unite k n x f) (unite k n x g) := Quotient.eq
  rw [ht,LoopComparison.joined,LoopComparison.joined]
  refine ⟨fun h => ?_,fun h => h.map (unite k n x).continuous⟩
  simpa only [Homeomorph.symm_apply_apply] using h.map (unite k n x).symm.continuous

variable [NeZero n]

lemma classOf_const : classOf (GenLoop.const : Nested k n x) = 0 := by
  rfl

def join (a b : Loops n x) : Loops n x := GenLoop.transAt 0 b a

lemma join_base : join (base n x) (base n x) = base n x := by
  apply GenLoop.ext
  intro z
  change (if _ then x else x) = x
  split <;> rfl

lemma join_cont : Continuous (fun p : Loops n x × Loops n x => join p.1 p.2) := by
  unfold join
  simp_rw [←GenLoop.fromLoop_trans_toLoop]
  exact (GenLoop.continuous_fromLoop _).comp
    (Path.continuous_trans.comp (((GenLoop.continuous_toLoop _).comp continuous_snd).prodMk
      ((GenLoop.continuous_toLoop _).comp continuous_fst)))

lemma inl_update (z : Fin k ⊕ Fin n → I) (v : I) :
    (fun j => Function.update z (Sum.inr 0) v (Sum.inl j)) = (fun j => z (Sum.inl j)) := by
  funext j
  rw [Function.update_of_ne (by simp)]

lemma inr_update (z : Fin k ⊕ Fin n → I) (v : I) :
    (fun j => Function.update z (Sum.inr 0) v (Sum.inr j)) =
      Function.update (fun j => z (Sum.inr j)) 0 v := by
  funext j
  by_cases h : j = 0
  · subst j
    simp
  simp [Function.update_of_ne,h]

instance distinct [NeZero k] : Nontrivial (Fin k ⊕ Fin n) :=
  ⟨.inl 0,.inr 0,by simp⟩

omit [NeZero n] in
lemma unite_eval (f : Nested k n x) (t : Fin k ⊕ Fin n → I) :
    unite k n x f t = f (fun i => t (.inl i)) (fun j => t (.inr j)) := rfl

lemma unite_join {f g h : Nested k n x}
    (e : ∀ z, h z = join (f z) (g z)) :
    unite k n x h = GenLoop.transAt (.inr 0) (unite k n x g) (unite k n x f) := by
  apply GenLoop.ext
  intro t
  rw [unite_eval,e]
  unfold join GenLoop.transAt
  simp only [GenLoop.coe_copy,unite_eval,inl_update,inr_update]

lemma classOf_join {f g h : Nested k n x}
    (e : ∀ z, h z = join (f z) (g z)) :
    classOf h = classOf f + classOf g := by
  have E := HomotopyGroup.mul_spec (i:=Sum.inr (0 : Fin n))
    (p:=unite k n x f) (q:=unite k n x g)
  rw [←unite_join e] at E
  exact congrArg Additive.ofMul E.symm

end FiniteOrderTools.Hur
