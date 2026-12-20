import FirstOrder.LPrismBase
import FiniteDirect.StripPrism

/-!
# The signed conjugation prism on actual transport arrays

Affine height is evaluated on each of the two transported parameters.
All side and face restrictions hold on the entire array. The two end
maps are precisely the identity and the actor at time one.
-/

noncomputable section
namespace HTFirst.Local

open FiniteTransport FiniteOrderTools Strip

variable {n k m : ℕ} {I : Type}

namespace Prism

theorem pull_during (A : Actor n I) (T : Arr n I k) (b : V k → Bool) (v : V m → V k) :
    during A (clock (b ∘ v)) (clock_time _) (pull v T) =
      pull v (during A (clock b) (clock_time _) T) := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext s t x
  simp only [during,walk,pull,FiniteTransport.take,FiniteTransport.restrict,clock_pull]

def panels (A : Actor n I) :
    Strip.Map ((obj n I).prod (Obj.tuples Bool)) (obj n I) where
  app x := during A (clock x.2) (clock_time _) x.1
  natural v x := pull_during A x.1 x.2 v

def movie (A : Actor n I) : Movie (obj n I) (obj n I) := Movie.ofMap (panels A)

theorem start (A : Actor n I) (T : (obj n I).simplex k) : (movie A).endpoint false T = T := by
  rw [movie,Movie.endpoint_ofMap]
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext s t x
  simp only [panels,during,walk,clock_off,A.start]
  rfl

theorem finish (A : Actor n I) (T : (obj n I).simplex k) : (movie A).endpoint true T = act A T := by
  rw [movie,Movie.endpoint_ofMap]
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext s t x
  simp only [panels,during,walk,clock_on,act]

theorem send_false (A : Actor n I) (z : (obj n I).Ch k) : (movie A).send false k z = z := by
  apply Obj.on_support _ LinearMap.id z
  intro T _
  rw [Movie.send_gen,start,LinearMap.id_apply]

theorem send_true (A : Actor n I) (z : (obj n I).Ch k) :
    (movie A).send true k z = (conjugate A).push k z := by
  apply Obj.on_support _ _ z
  intro T _
  rw [Movie.send_gen,finish,Strip.Map.push_gen]
  rfl

end Prism

theorem prism_boundary (A : Actor n I) (z : (obj n I).Ch (k+1)) :
    (obj n I).d (k+1) ((Prism.movie A).prism (k+1) z) +
        (Prism.movie A).prism k ((obj n I).d k z) = (conjugate A).push (k+1) z - z := by
  rw [(Prism.movie A).boundary z (fun _ _ => trivial),Prism.send_true,Prism.send_false]

theorem prism (A : Actor n I) (z : (obj n I).Ch (k+1)) (hz : (obj n I).d k z = 0) :
    ∃ w : (obj n I).Ch (k+2), (obj n I).d (k+1) w = (conjugate A).push (k+1) z - z := by
  refine ⟨(Prism.movie A).prism (k+1) z,?_⟩
  simpa only [hz,map_zero,add_zero] using prism_boundary A z

end HTFirst.Local
