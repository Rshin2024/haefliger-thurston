import FiniteSlotAWFormula

/-!
# The correction with one fixed observed second simplex

Writing the correction as an additive operator on the whole first
row allows cancellations that do not hold on individual pairs.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Relative
open Placement.Linear Placement.Linear.Model
open Placement.Linear.Pairing (ord ord_length)
open Refinement.Tuples

variable {M N L : Model} {A : Action M} {J : Type} {n m p : ℕ}
  {P : M.A →+ M.A} {Q : Equations A J} {B : Faces M} {z : M.A}

def front (M : Model) (u : List (Fin (p+1))) :=
  byDegree (M:=M) (n:=p) (fun x => Model.simplex x (word u))

lemma front_gen (u : List (Fin (p+1))) (x : M.obj p) :
    front M u (gen x) = Model.simplex x (word u) := byDegree_gen _ _

lemma front_space {u : List (Fin (p+1))} (e : u.length = n+1) (h : z ∈ B.space p) :
    front M u z ∈ B.space n := by
  obtain ⟨v,rfl⟩ := AffinePlot.Stairs.vector_of_length u e
  apply Refinement.map_of_span _ h
  rintro _ ⟨x,hx,rfl⟩
  rw [front_gen,simplex_vector]
  exact B.gen_space (B.pull hx v)

lemma front_kernel (T : Test A) {u : List (Fin (p+1))} (e : u.length = n+1) (h : z ∈ T.ker p) :
    front M u z ∈ T.ker n := by
  obtain ⟨v,rfl⟩ := AffinePlot.Stairs.vector_of_length u e
  apply Refinement.map_of_span _ h
  rintro _ ⟨x,y,hxy,rfl⟩
  rw [map_sub,front_gen,front_gen,simplex_vector,simplex_vector]
  exact pair_gen (R:=T.same) (T.pull hxy v)

lemma project_face (G : Map N L) (a : N.obj n) (v : List (Fin (n+1))) :
    G.linear (Model.simplex a (word v)) = Model.simplex (G.f a) (word v) := by
  cases v with
  | nil => rw [Model.simplex,Model.simplex,draw_empty,draw_empty,map_zero]
  | cons i v =>
    obtain ⟨u,e⟩ := AffinePlot.Stairs.vector_of_length (i::v) (List.length_cons ..)
    rw [← e,simplex_vector,simplex_vector,Map.linear_gen,G.pull]

def term (P : M.A →+ M.A) (T : Test A) (a : N.obj p) :
    Cut.Pair (Fin (p+1)) (M.A →+ (both T.quotient N).A) := fun u v =>
  ((factor T.quotient N).mix.cross.flip (Model.simplex a (word v))).comp
    (T.project.linear.comp (P.comp (front M u)))

def evaluate (P : M.A →+ M.A) (T : Test A) (a : N.obj p) :=
  Cut.run (term P T a) [] (ord p)

lemma term_apply (P : M.A →+ M.A) (T : Test A) (a : N.obj p) (u v : List (Fin (p+1))) (z : M.A) :
    term P T a u v z = (factor T.quotient N).mix.cross (T.project.linear (P (front M u z)))
      (Model.simplex a (word v)) := rfl

theorem evaluate_zero (hp : Q.Primitive B p P) (j : J) (a : N.obj p)
    (hz : z ∈ B.space p) (he : z ∈ Q.compact.ker p) (hs : z ∈ (Q.sheet j).ker p) :
    evaluate P (Q.sheet j) a z = 0 := by
  change evaluate P (Q.sheet j) a ∈ (AddMonoidHom.eval z).ker
  apply Cut.run_mem
  intro s i t e
  have hl : p+1 = s.length + (t.length+1) := by
    simpa only [List.nil_append,ord_length,List.length_append,List.length_cons] using
      congrArg List.length e
  change term _ _ _ _ _ z = 0
  rw [term_apply]
  by_cases h : s.length < p
  · have hv : (s++[i]).length = s.length + 1 := by rw [List.length_append,List.length_singleton]
    have hk := hp.sheet _ h _ (front_space hv hz) (front_kernel _ hv he) j (front_kernel _ hv hs)
    rw [((Q.sheet j).ker_iff.mp hk).2,map_zero,AddMonoidHom.zero_apply]
  obtain rfl : t = [] := List.length_eq_zero_iff.mp (by omega)
  rw [last_face,Pairing.cross_right]

end HaefligerThurston.FiniteSlot.Relative
