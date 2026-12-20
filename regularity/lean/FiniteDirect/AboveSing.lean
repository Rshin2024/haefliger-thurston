import FiniteDirect.Order
import FiniteDirect.AboveChains
import FiniteDirect.AboveDetect
import FiniteDirect.FoldAffine

/-!
# Ordinary singular simplices as a system with affine probes

The cylinder prism is read by convex interpolation of its Boolean end
labels in the unit interval.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.Above
open Strip AffinePlot Hur
open FiniteTransport.Box (affineContinuous bary_vertex)
open scoped Topology unitInterval
variable {m k j : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def affineMap (v : Probe m k) : C(S m,S k) := ⟨bary v,affineContinuous v⟩

@[simp] lemma affine_corner (v : Probe m k) (i : V m) :
    affineMap v (corner i) = v i := bary_corner v i

def indexMap (u : V m → V k) : C(S m,S k) :=
  ⟨stdSimplex.map u,stdSimplex.continuous_map u⟩

lemma affine_vertex (u : V m → V k) :
    affineMap (corner ∘ u) = indexMap u := ContinuousMap.ext (bary_vertex u)

lemma affine_precomp (v : Probe k j) (u : V m → V k) :
    (affineMap v).comp (indexMap u) = affineMap (v ∘ u) := by
  rw [← affine_vertex]
  apply ContinuousMap.ext
  intro x
  exact (bary_comp v (corner ∘ u) x).trans (congrArg (fun w => bary w x)
    (funext fun i => bary_corner v (u i)))

lemma affine_face (i : Fin (k+2)) : affineMap (facePoints i) = insert i :=
  affine_vertex i.succAbove

abbrev sing (Y : Type) [TopologicalSpace Y] : Obj where
  simplex k := C(S k,Y)
  pull u f := f.comp (indexMap u)
  pull_id f := ContinuousMap.ext fun x => congrArg f (stdSimplex.map_id_apply x)
  pull_comp u v f := ContinuousMap.ext fun x => congrArg f (stdSimplex.map_comp_apply v u x)

def singularAffine (Y : Type) [TopologicalSpace Y] : Affine (sing Y) where
  read v f := f.comp (affineMap v)
  vertex v f := by rw [affine_vertex]
  comp u v f := ContinuousMap.ext fun x => congrArg (fun z => f z) (bary_comp u v x)

def singMap (f : C(X,Y)) : Strip.Map (sing X) (sing Y) where
  app g := f.comp g
  natural _ _ := rfl

def timePoints (b : V k → Bool) : Probe k 1 :=
  fun i => if b i then corner 1 else corner 0

def timeLabel (b : V k → Bool) : C(S k,I) :=
  ⟨fun x => ⟨(bary (timePoints b) x).val 1,positive _ 1,by
    let t := bary (timePoints b) x
    have a := Finset.single_le_sum (f:=t.val) (fun i _ => positive t i)
      (Finset.mem_univ (1 : Fin 2))
    exact a.trans (weights t).le⟩,
    ((continuous_apply 1).comp (affineContinuous _).subtype_val).subtype_mk _⟩

lemma time_pull (b : V k → Bool) (u : V m → V k) (t : S m) :
    timeLabel b (indexMap u t) = timeLabel (b ∘ u) t :=
  Subtype.ext (congrArg (fun z : S 1 => z.val 1)
    (ContinuousMap.congr_fun (affine_precomp (timePoints b) u) t))

lemma time_const (b : Bool) (t : S k) :
    timeLabel (fun _ => b) t = if b then 1 else 0 := by
  have h (q : Point 1) : bary (fun _ : V k => q) t = q := Subtype.ext (mix_const _ t)
  apply Subtype.ext
  change (bary (timePoints (fun _ => b)) t).val 1 = (if b then 1 else 0 : I).val
  cases b
  · change (bary (fun _ => corner (0 : Fin 2)) t).val 1 = 0
    rw [h]
    exact Pi.single_eq_of_ne (by decide : (1:Fin 2) ≠ 0) (1:ℝ)
  · change (bary (fun _ => corner (1 : Fin 2)) t).val 1 = 1
    rw [h]
    change (Pi.single (1:Fin 2) (1:ℝ) : Fin 2 → ℝ) 1 = 1
    simp

def timeEval (Y : Type) [TopologicalSpace Y] :
    Strip.Map ((sing C(I,Y)).prod (Obj.tuples Bool)) (sing Y) where
  app f := ⟨fun t => f.1 t (timeLabel f.2 t), f.1.continuous.eval (timeLabel _).continuous⟩
  natural u f := by
    apply ContinuousMap.ext
    intro t
    exact congrArg (f.1 (indexMap u t)) (time_pull f.2 u t).symm

def movie (Y : Type) [TopologicalSpace Y] : Movie (sing C(I,Y)) (sing Y) :=
  Movie.ofMap (timeEval Y)

def endpoint (b : Bool) (p : C(S k,C(I,Y))) : C(S k,Y) :=
  ⟨fun t => p t (if b then 1 else 0),p.continuous.eval continuous_const⟩

lemma movie_gen (b : Bool) (p : C(S k,C(I,Y))) :
    (movie Y).send b k ((sing C(I,Y)).gen p) = (sing Y).gen (endpoint b p) := by
  rw [Movie.send_gen,movie,Movie.endpoint_ofMap]
  exact congrArg (sing Y).gen
    (ContinuousMap.ext fun t => congrArg (p t) (time_const b t))

lemma movie_pair {A : Type} [AddCommGroup A] {w : C(S (k+1),Y) → A}
    (hw : Cocycle w) {z : (sing C(I,Y)).Ch (k+1)} (hz : (sing C(I,Y)).d k z = 0) :
    pair (sing Y) w ((movie Y).send true _ z) =
      pair (sing Y) w ((movie Y).send false _ z) :=
  (movie Y).cocycle w hw z (fun _ _ => trivial) hz

end FiniteOrderTools.FiniteGerms.Above
