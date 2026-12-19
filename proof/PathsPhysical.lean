import PathsFrames

/-!
# Evaluation data on one lifted flag

Every coefficient slot has its actual Euclidean compression. Every
edge has controlled forward and reverse linear parts and an exact
scalar action on the initial block.
-/

noncomputable section
namespace HaefligerThurston.Paths.Spectrum
open Assembly.Frame Assembly.Prism Real
open scoped Classical

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : I → Space E} {xs : List I} {x y : Chart I E} {l r : ℝ}

def lambda (x : Chart I E) := x.log (block x)

structure VertexData (V : I → Space E) (xs : List I) (l r : ℝ) (x : Chart I E) : Prop where
  flag : (xs.map V).Pairwise (· ≤ ·)
  owner : x.owner ∈ xs
  listed : block x ∈ xs.map V
  allowed : block x ≤ V x.owner
  profile : Step (xs.map V) x.log
  uniform : ∀ U, 0 ≤ x.log U ∧ x.log U ≤ r
  outside : ∀ U, ¬U ≤ V x.owner → x.log U = 0
  level : l ≤ lambda x
  scalar : ∀ U, U ≤ block x → x.log U = lambda x

structure EdgeData (V : I → Space E) (xs : List I) (l r : ℝ) (x y : Chart I E) : Prop where
  start : VertexData V xs l r x
  finish : VertexData V xs l r y
  nest : V x.owner ≤ V y.owner
  blocks : block x ≤ block y
  distance : ∀ U, |x.log U-y.log U| ≤ (xs.length:ℝ)

lemma vertex_data [Preorder I] {F : Flag I (Space E)} (a : F.V = lowers V)
    (t : (xs.map V).Pairwise (· ≤ ·)) (e : Produced V xs x) (v : F.Valid xs l r x) :
    VertexData V xs l r x := by
  obtain ⟨i,m,g⟩ := e.space
  have d := block_eq g
  have b : block x ∈ x.W := by rw [g,d];exact le_refl (V i)
  obtain ⟨s,w,q⟩ := v.scalar
  refine ⟨t,v.owner,by rw [d];exact List.mem_map_of_mem m,?_,e.logarithm,v.bound,?_,?_,?_⟩
  · have h := v.subset b; rw [a] at h;exact h
  · intro U h
    apply v.outside
    rw [a];exact h
  · rw [lambda,q _ b];exact w
  · intro U h
    rw [lambda,q _ b]
    apply q
    rw [g];rwa [d] at h

lemma edge_data [Preorder I] {F : Flag I (Space E)} (a : F.V = lowers V)
    (t : (xs.map V).Pairwise (· ≤ ·)) (e : Produced V xs x) (g : Produced V xs y)
    (b : F.Compatible xs l r (xs.length:ℝ) x y) : EdgeData V xs l r x y := by
  refine ⟨vertex_data a t e b.left,vertex_data a t g b.right,?_,sSup_le_sSup b.block,b.distance⟩
  have h := F.nested b.owner
  rw [a] at h
  exact lowers_le h

lemma evaluated [Preorder I] {F : Flag I (Space E)} {ys : List (Chart I E)}
    (a : F.V = lowers V) (s : F.Ready xs l r) (e : F.plan.Occurs xs ys) :
    Ordered (EdgeData V xs l r) ys := by
  have t : (xs.map V).Pairwise (· ≤ ·) := by
    apply List.pairwise_map.mpr
    exact s.ordered.imp fun e => lowers_le (by rw [← a];exact F.nested e)
  have u := produced a s.ordered e
  have b := Flag.compatible e s
  refine ⟨fun y hy => edge_data a t (u _ hy) (u _ hy) (b.same _ hy),?_⟩
  apply List.pairwise_iff_get.mpr
  intro i j h
  exact edge_data a t (u _ (List.get_mem _ _)) (u _ (List.get_mem _ _))
    (List.pairwise_iff_get.mp b.pairs i j h)

lemma VertexData.nonzero (d : VertexData V xs l r x) (n : ∀ i, V i ≠ ⊥) :
    block x ≠ ⊥ := by
  obtain ⟨i,_,e⟩ := List.mem_map.mp d.listed
  rw [← e];exact n _

lemma VertexData.realized (d : VertexData V xs l r x) : Realized x :=
  ⟨_,d.flag,d.profile⟩

lemma EdgeData.close (b : EdgeData V xs l r x y) :
    |lambda x-lambda y| ≤ (xs.length:ℝ) := by
  have a := b.distance (block x)
  rw [b.finish.scalar _ b.blocks] at a
  exact a

variable [FiniteDimensional ℝ E]

lemma VertexData.cost (d : VertexData V xs l r x) :
    ‖(frame x).toContinuousLinearMap‖ ≤ 2*(xs.length:ℝ)+1 ∧
    ‖(frame x).symm.toContinuousLinearMap‖ ≤ (2*(xs.length:ℝ)+1)*exp r := by
  simpa only [List.length_map] using frame_bound d.flag d.profile d.uniform

lemma VertexData.motion (d : VertexData V xs l r x) (z : E) :
    frame x z - z ∈ V x.owner ∧ (frame x).symm z - z ∈ V x.owner :=
  frame_fixed d.flag d.profile (List.mem_map_of_mem d.owner) d.outside z

lemma VertexData.compress (d : VertexData V xs l r x) (z : E) :
    (block x).starProjection (frame x z) = exp (-lambda x) • (block x).starProjection z := by
  rw [frame_apply d.realized,shrink,← mul_apply_eq_comp]
  rw [scalar_right d.flag (d.profile.function (fun u => exp (-u))) d.listed
    (c:=exp (-lambda x)) (fun U h => by rw [d.scalar U h])]
  rfl

lemma EdgeData.ratio_cost (d : EdgeData V xs l r x y) :
    ‖(ratio x y).toContinuousLinearMap‖ ≤ (2*(xs.length:ℝ)+1)*exp (xs.length:ℝ) ∧
    ‖(ratio x y).symm.toContinuousLinearMap‖ ≤ (2*(xs.length:ℝ)+1)*exp (xs.length:ℝ) := by
  constructor
  · simpa only [List.length_map] using ratio_bound d.start.flag d.start.profile d.finish.profile
      (fun U => (abs_le.mp (d.distance U)).2)
  · have e : ∀ U, y.log U-x.log U ≤ (xs.length:ℝ) :=
      fun U => by linarith [(abs_le.mp (d.distance U)).1]
    have c := ratio_bound d.start.flag d.finish.profile d.start.profile e
    rw [List.length_map] at c
    exact c

lemma EdgeData.ratio_scalar (d : EdgeData V xs l r x y) (z : E) :
    (block x).starProjection (ratio x y z) =
    exp (lambda x - lambda y) • (block x).starProjection z := by
  change (block x).starProjection (frame y ((frame x).symm z)) = _
  rw [frame_apply d.finish.realized,frame_inverse d.start.realized,← mul_apply_eq_comp (shrink y) (enlarge x) z,
    ratio_eq d.start.flag d.start.profile d.finish.profile,← mul_apply_eq_comp]
  erw [scalar_right d.start.flag ((d.start.profile.sub d.finish.profile).function exp)
    d.start.listed (c:=exp (lambda x-lambda y))
    (fun U h => by rw [Pi.sub_apply,d.start.scalar _ h,d.finish.scalar _ (h.trans d.blocks)])]
  rfl

lemma EdgeData.ratio_on (d : EdgeData V xs l r x y) {z : E} (hz : z ∈ block x) :
    ratio x y z = exp (lambda x - lambda y) • z := by
  change frame y ((frame x).symm z) = _
  rw [frame_apply d.finish.realized,frame_inverse d.start.realized,← mul_apply_eq_comp,
    ratio_eq d.start.flag d.start.profile d.finish.profile]
  have a := scalar_left d.start.flag ((d.start.profile.sub d.finish.profile).function exp)
    d.start.listed (c:=exp (lambda x-lambda y))
    (fun U h => by rw [Pi.sub_apply,d.start.scalar _ h,d.finish.scalar _ (h.trans d.blocks)])
  have b := DFunLike.congr_fun a z
  rw [mul_apply_eq_comp,smul_apply,Submodule.starProjection_eq_self_iff.mpr hz] at b
  exact b

end HaefligerThurston.Paths.Spectrum
