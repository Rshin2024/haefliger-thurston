import TransportCore.AssemblyMatching
import TransportCore.AssemblyPlacement

/-!
# Killing the two ends of a bounded family of edges

An edge cycle is split by the two endpoint ranks and by one finite
operation type. We test the matching maps on compact generators of
the simultaneous source. The test uses ordinary chain representatives
and geometric motions. The conclusion applies to every projected cycle,
including cycles which did not lift before a finite split.
-/

namespace FiniteOrderTools.Assembly
noncomputable section

variable {A B G H V W U I J P K D E : Type}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup G] [AddCommGroup H]
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
  {X : Complex V} {Y : Complex A} {p : ℕ}

namespace Complex

def null (X : Complex V) (p : ℕ) (f : X.H p →+ B) : AddSubgroup V :=
  ((f.comp (X.cls p)).ker).map (X.cycles p).subtype

lemma null_iff (f : X.H p →+ B) (x : X.cycles p) :
    x.val ∈ X.null p f ↔ f (X.cls p x) = 0 := by
  constructor
  · rintro ⟨y,hy,h⟩
    have e : y = x := Subtype.ext h
    exact e ▸ (show f (X.cls p y) = 0 from hy)
  · exact fun h => ⟨x,h,rfl⟩

lemma bounds_null (f : X.H p →+ B) : X.bounds p ≤ X.null p f := by
  intro v hv
  apply (null_iff f ⟨v,X.bounds_le p hv⟩).mpr
  rw [(X.cls_zero _ _).mpr hv,map_zero]

lemma difference_null (f : X.H p →+ B) (x y : X.cycles p)
    (h : f (X.cls p x) = f (X.cls p y)) : x.val - y.val ∈ X.null p f := by
  apply (null_iff f (x-y)).mpr
  rw [map_sub,map_sub,h,sub_self]

end Complex

def supp (x : I → G) : Set I := {i | x i ≠ 0}

variable {L : Slots I G V} {R : Slots J H W} {C : Strips R D B U}

def Active (L : Slots I G V) (i : I) : Prop :=
  ∃ n, ∃ z ∈ L.X.chain n, L.eval z i ≠ 0

/-- One source and one target per edge, with the signs fixed by the
chosen edge orientation. A zero leg may use the other endpoint's anchor. -/
structure Edges (L : Slots I G V) (J H P K : Type) [AddCommGroup H] where
  left : Leg I J G H
  right : Leg I J G H
  kind : I → K
  touch : I → P → Prop
  anchor : J → P
  controlled : ∀ n, ∀ z ∈ L.X.chain n, Bounded touch (supp (L.eval z))
  start : ∀ i, Active L i → touch i (anchor (left.endpoint i))
  finish : ∀ i, Active L i → touch i (anchor (right.endpoint i))

namespace Edges

variable (F : Edges L J H P K)

structure Matching (S : Set I) : Prop where
  active : ∀ i ∈ S, Active L i
  left : Set.InjOn F.left.endpoint S
  right : Set.InjOn F.right.endpoint S
  uniform : ∀ i ∈ S, ∀ j ∈ S, F.kind i = F.kind j

def boundary (x : I → G) :=
  F.left.gather (supp x) x - F.right.gather (supp x) x

/-- The only vertical input for the edge row is generation. In the
application the selected-sheet terms have zero homology, so no
generator has to be supplied for those terms. -/
structure Tests (T : Placement C Y p) (E : Type) where
  generator : E → L.X.H p
  span : Function.Surjective (FreeAbelianGroup.lift generator)
  left : ∀ S, F.Matching S → F.left.Allowed L R S
  right : ∀ S, F.Matching S → F.right.Allowed L R S
  tracks : ∀ S (m : F.Matching S) e,
    ∃ x y : Y.cycles p,
      T.Represents ((left S m).face.map p (L.project.map p (generator e))) x ∧
      T.Represents ((right S m).face.map p (L.project.map p (generator e))) y ∧
      Move Y p x y

variable {F : Edges L J H P K} {T : Placement C Y p}

lemma Tests.on_matching (g : F.Tests T E) {S : Set I} (m : F.Matching S) (z : L.Q.H p) :
    T.value ((g.left S m).face.map p z) = T.value ((g.right S m).face.map p z) := by
  obtain ⟨w,rfl⟩ := L.project_surjective p z
  let a := T.value.comp (((g.left S m).face.map p).comp (L.project.map p))
  let b := T.value.comp (((g.right S m).face.map p).comp (L.project.map p))
  apply agree_on_generators g.generator g.span a b _ w
  intro e
  obtain ⟨x,y,hx,hy,r⟩ := g.tracks S m e
  exact hx.eval.trans (r.equal.trans hy.eval.symm)

lemma Tests.piece (g : F.Tests T E) {S : Set I} (m : F.Matching S) (z : L.Q.cycles p) :
    F.left.gather S z - F.right.gather S z ∈ R.Q.null p T.value := by
  have e := g.on_matching m (L.Q.cls p z)
  rw [ChainMap.map_cls,ChainMap.map_cls] at e
  exact Complex.difference_null T.value _ _ e

/-- The actual aggregate edge relation, without global finite-valence
or a summation operation on infinitely many homology classes. -/
theorem Tests.kill [Fintype K] (g : F.Tests T E) {x : I → G} (hx : x ∈ L.Q.cycles p) :
    F.boundary x ∈ R.Q.null p T.value := by
  obtain ⟨z,hz,rfl⟩ := (L.Q.cycle p).mp hx |>.1
  let S := supp (L.eval z)
  obtain ⟨n,b⟩ := F.controlled p z hz
  have a : ∀ i ∈ S, Active L i := fun _ h => ⟨p,z,hz,h⟩
  have l : ∀ i ∈ S, F.touch i (F.anchor (F.left.endpoint i)) :=
    fun i hi => F.start i (a i hi)
  have r : ∀ i ∈ S, F.touch i (F.anchor (F.right.endpoint i)) :=
    fun i hi => F.finish i (a i hi)
  obtain ⟨c,mc⟩ := b.matchings F.left.endpoint F.right.endpoint F.anchor F.anchor l r F.kind
  have lf : F.left.FiniteAt S := b.finite_at _ _ l
  have rf : F.right.FiniteAt S := b.finite_at _ _ r
  rw [boundary,F.left.partition lf c,F.right.partition rf c,← Finset.sum_sub_distrib]
  apply sum_mem
  intro k _
  have m : F.Matching (S ∩ fiber c k) := {
    active := fun _ h => a _ h.1
    left := (mc k).1
    right := (mc k).2.1
    uniform := fun i hi j hj => ((mc k).2.2 i hi).trans ((mc k).2.2 j hj).symm }
  exact g.piece m ⟨_,hx⟩

end Edges

end
end FiniteOrderTools.Assembly
