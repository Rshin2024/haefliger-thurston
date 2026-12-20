import FirstOrder.Model
import TransportCore.PlaceComplexMap
import TransportCore.AssemblyArrays
import TransportCore.PlaceAWBinary

/-! Splicing arrays and detecting a homology class on complementary slot sets. -/
noncomputable section
namespace HTFirst
open FiniteOrderTools FiniteOrderTools.Placement.Linear

variable {n k m : ℕ} {I : Type} {U : Set I}

/-- Select the first array on U and the second on its complement. -/
def splice (U : Set I) (a b : Arr n I k) : Arr n I k := by
  classical
  refine ⟨fun i => if i ∈ U then a.val i else b.val i, ?_⟩
  intro ε hε
  filter_upwards [a.property ε hε, b.property ε hε] with i ha hb
  split
  · exact ha
  · exact hb

lemma splice_mem (a b : Arr n I k) {i : I} (h : i ∈ U) :
    (splice U a b).val i = a.val i := by
  simp [splice, h]

lemma splice_out (a b : Arr n I k) {i : I} (h : i ∉ U) :
    (splice U a b).val i = b.val i := by
  simp [splice, h]

lemma splice_self (U : Set I) (a : Arr n I k) : splice U a a = a := by
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ U
  · exact splice_mem a a hi
  · exact splice_out a a hi

lemma splice_pull (U : Set I) (a b : Arr n I k) (v : Fin (m+1) → Fin (k+1)) :
    pull v (splice U a b) = splice U (pull v a) (pull v b) := by
  apply Subtype.ext
  funext i
  change FiniteTransport.take v ((splice U a b).val i) = _
  by_cases hi : i ∈ U
  · rw [splice_mem _ _ hi, splice_mem _ _ hi]
    rfl
  · rw [splice_out _ _ hi, splice_out _ _ hi]
    rfl

/-- Keep the selected slots and replace every other transport by the identity. -/
def mask (n : ℕ) {I : Type} (U : Set I) : Model.Map (X n I) (X n I) where
  f x := splice U x (base n I _)
  based _ := splice_self _ _
  pull x v := (splice_pull U x (base n I _) v).symm

lemma mask_mem (x : Arr n I k) {i : I} (h : i ∈ U) :
    ((mask n U).f x).val i = x.val i :=
  splice_mem x (base n I k) h

lemma mask_out (x : Arr n I k) {i : I} (h : i ∉ U) :
    ((mask n U).f x).val i = idle n k :=
  splice_out x (base n I k) h

lemma mask_empty (x : Arr n I k) : (mask n (∅ : Set I)).f x = base n I k :=
  Subtype.ext (funext fun i => mask_out x (Set.notMem_empty i))

lemma mask_all (x : Arr n I k) : (mask n (Set.univ : Set I)).f x = x :=
  Subtype.ext (funext fun i => mask_mem x (Set.mem_univ i))

lemma mask_meet (S T : Set I) (x : Arr n I k) :
    (mask n S).f ((mask n T).f x) = (mask n (S ∩ T)).f x := by
  apply Subtype.ext
  funext i
  by_cases hs : i ∈ S
  · refine (mask_mem ((mask n T).f x) hs).trans ?_
    by_cases ht : i ∈ T
    · exact (mask_mem x ht).trans (mask_mem x (Set.mem_inter hs ht)).symm
    · exact (mask_out x ht).trans (mask_out x (show i ∉ S ∩ T from fun h => ht h.2)).symm
  · exact (mask_out ((mask n T).f x) hs).trans
      (mask_out x (show i ∉ S ∩ T from fun h => hs h.1)).symm

open Model in
def masks (n : ℕ) (I : Type) : Assembly.Masks (X n I).complex I where
  cut U := (mask n U).chain
  empty k z hz := by
    apply AddMonoidHom.mem_ker.mp
    apply (AddSubgroup.closure_le _).mpr _ hz
    rintro _ ⟨x, rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    rw [Map.chain_red, show (mask n ∅).f x = (X n I).base k from mask_empty x, red_base]
  full k z _ := by
    apply on_gen (g:=AddMonoidHom.id _)
    intro l x
    change (mask n (Set.univ : Set I)).linear (gen x) = gen x
    rw [Map.linear_gen, show (mask n Set.univ).f x = x from mask_all x]
  meet S T k z _ := by
    apply on_gen (f:=(mask n S).linear.comp (mask n T).linear)
    intro l x
    change (mask n S).linear ((mask n T).linear (gen x)) = (mask n (S ∩ T)).linear (gen x)
    rw [Map.linear_gen, Map.linear_gen, Map.linear_gen]
    exact congrArg (Model.gen (M:=X n I)) (mask_meet S T x)

private def spliceId (M : Model) : Model.Map M M where
  f x := x
  based _ := rfl
  pull _ _ := rfl

def binary (n : ℕ) {I : Type} (U : Set I) : Binary (X n I) (X n I) (X n I) where
  mix := {
    pair x y := splice U x y
    based _ := splice_self _ _
    natural x y v := splice_pull U x y v }
  first := spliceId _
  second := spliceId _
  reconstruct _ := splice_self _ _

lemma binary_left (n : ℕ) (U : Set I) : (binary n U).left = mask n U := rfl

lemma binary_right (n : ℕ) (U : Set I) : (binary n U).right = mask n Uᶜ := by
  have eq {M N : Model} {f g : Model.Map M N}
      (h : ∀ l (x : M.obj l), f.f x = g.f x) : f = g := by
    cases f
    cases g
    congr
    funext l x
    exact h l x
  apply eq
  intro l x
  change splice U (base n I l) x = (mask n Uᶜ).f x
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ U
  · exact (splice_mem (base n I l) x hi).trans
      (mask_out x (show i ∉ Uᶜ from fun h => h hi)).symm
  · exact (splice_out (base n I l) x hi).trans (mask_mem x (show i ∈ Uᶜ from hi)).symm

theorem masks_detect {p : ℕ} (low : Assembly.Basis.AcyclicBelow (X n I).complex (p+1)) :
    (masks n I).Detect (p+1) :=
  Binary.detect _ (binary n) low
    (fun U => congrArg Model.Map.chain (binary_left n U))
    (fun U => congrArg Model.Map.chain (binary_right n U))

end HTFirst
