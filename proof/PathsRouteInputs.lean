import PathsRouteGuide

/-!
# Passing all simultaneous sheet tests before path expansion

The raw signed expressions are tested only after accumulation by
object. The degreewise projector recovers that whole coefficient.
Its linearity lets us estimate each raw occurrence separately.
-/

noncomputable section
namespace HaefligerThurston.Paths.Manual
open Fourier Fourier.Graph Smooth Refinement Refinement.Tuples Localize Sheets
open Finsupp (single singleAddHom liftAddHom liftAddHom_apply_single)
open scoped Diagram Classical

variable {ι I : Type} [Fintype ι] {p t k r n m j : ℕ}
  {B : Manual ι I p} {D : Localize.Gate ι p t} {i l : I}
  {z : Bundle ι} {u : I →₀ Bundle ι}

def columns (B : Manual ι I p) (D : Localize.Gate ι p t) (k : ℕ) :=
  Cut.entry B.height (fun i d z => B.active i ∧ B.saved D k i d z) (p+1)

lemma at_object (e : Terms (B.columns D k) m u) (i : I) :
    Terms (B.saved D k i (p+1-B.height i)) m (u i) := by
  rw [← mul_one m]
  apply e.map (Finsupp.applyAddHom i)
  rintro _ ⟨j,d,z,h,⟨_,g⟩,rfl⟩
  change Terms _ _ (single j z i)
  by_cases q : i=j
  · subst j;rw [Finsupp.single_eq_same,show p+1-B.height i=d by omega]
    exact Terms.single g
  rw [Finsupp.single_eq_of_ne q];exact Terms.empty

lemma active_input (e : Terms (B.columns D k) m u) : u ∈ held (Bundle ι) B.active := by
  apply e.mem
  rintro _ ⟨i,d,z,_,⟨a,_⟩,rfl⟩
  exact held_single a z

def groupAt (B : Manual ι I p) (D : Localize.Gate ι p t) (k : ℕ) (i : I) :=
  (Pos.linear _).comp (Joint.encode D (k+1) (B.stage i) (B.label i).walls (B.list i))

def groupColumn (B : Manual ι I p) (D : Localize.Gate ι p t) (k : ℕ) :
    (I →₀ Bundle ι) →+ I →₀ Bundle ι :=
  liftAddHom fun i => (singleAddHom i).comp (B.groupAt D k i)

lemma groupColumn_single (i : I) (z : Bundle ι) :
    B.groupColumn D k (single i z) = single i (B.groupAt D k i z) := liftAddHom_apply_single _ _ _

variable [Nonempty ι]

lemma groupColumn_fixed (v : k+Paths.reserve p≤t) (e : Terms (B.columns D k) m u)
    (test : ∀ i, memberOf (B.list i) (u i)) : B.groupColumn D k u = u := by
  apply each_eq _ (AddMonoidHom.id _)
  intro i _
  rw [groupColumn_single,groupAt,AddMonoidHom.comp_apply,
    Joint.encode_fix (at_object e i) (lower_start v) (by omega) (test i)]
  rfl

variable [DecidableEq ι]

theorem input_cost (v : k+Paths.reserve p≤t) (e : Terms (B.columns D k) m u)
    (test : ∀ i, memberOf (B.list i) (u i)) :
    Terms ((B.guide D k v).input B.height) (m*2^(p+1)) u := by
  rw [← groupColumn_fixed v e test]
  apply e.map
  rintro _ ⟨i,d,z,h,⟨u,a⟩,rfl⟩
  rw [groupColumn_single,groupAt,AddMonoidHom.comp_apply]
  have b := Joint.encode_price (B.list i) (Terms.single a) (lower_start v) (by omega)
  rw [one_mul] at b
  refine (b.enlarge (Nat.pow_le_pow_right (by decide : 0<2) (show d≤p+1 by omega))).change
    ((singleAddHom i).comp (Pos.linear _)) ?_
  rintro _ ⟨y,g,rfl⟩
  rw [AddMonoidHom.comp_apply,Pos.linear_one,one_smul]
  refine ⟨i,y,d,?_,h,rfl⟩
  refine ⟨.inl u,?_⟩
  change B.token D (level p k (p+2)) i d y
  rw [level_start];exact g

end HaefligerThurston.Paths.Manual
