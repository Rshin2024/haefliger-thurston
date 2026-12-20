import FiniteDirect.Order
import FiniteDirect.GermDerivative

/-! A string in a groupoid may be indexed by all pairs of vertices.
The resulting redundant coordinates make all face restrictions and
the action of the derivative strictly componentwise. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

abbrev IX (k : ℕ) := Fin (k+1)
variable {m : ℕ} {G : Type} [Group G] [TopologicalSpace G]

structure StringLaw (v : IX k → E) (a : IX k → IX k → Arrow E) : Prop where
  source : ∀ i j, src (a i j) = v i
  target : ∀ i j, tgt (a i j) = v j
  identity : ∀ i, a i i = unit (v i)
  product : ∀ i j l, RepresentsProduct (a i j) (a j l) (a i l)

abbrev Strings (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  {p : (IX k → E) × (IX k → IX k → Arrow E) // StringLaw p.1 p.2}

/-- All pairs of vertices, with aᵢⱼ followed by aⱼₗ represented by aⱼₗ * aᵢⱼ. -/
structure GroupLaw (a : IX k → IX k → G) : Prop where
  identity : ∀ i, a i i = 1
  product : ∀ i j l, a i l = a j l * a i j

abbrev Lists (G : Type) [Group G] (k : ℕ) := {a : IX k → IX k → G // GroupLaw a}

def atVertex (x : E) (k : ℕ) : Strings E k :=
  ⟨(fun _ => x,fun _ _ => unit x),fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,
    fun _ _ _ => by
      have h := comp_prop (unit x) (unit x) rfl
      exact (congrArg (RepresentsProduct (unit x) (unit x)) (comp_unit (unit x))).mp h⟩

def neutral (G : Type) [Group G] (k : ℕ) : Lists G k :=
  ⟨fun _ _ => 1,fun _ => rfl,fun _ _ _ => (one_mul _).symm⟩

def restrictΓ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : IX m → IX k) : C(Strings E k,Strings E m) :=
  ⟨fun x => ⟨(fun i => x.val.1 (v i),fun i j => x.val.2 (v i) (v j)),
    fun i j => x.property.source _ _,fun i j => x.property.target _ _,
    fun i => x.property.identity _,fun i j l => x.property.product _ _ _⟩,by fun_prop⟩

def restrictG (G : Type) [Group G] [TopologicalSpace G] (v : IX m → IX k) :
    C(Lists G k,Lists G m) :=
  ⟨fun x => ⟨fun i j => x.val (v i) (v j),fun i => x.property.identity _,
    fun i j l => x.property.product _ _ _⟩,by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact (continuous_apply (v j)).comp
        ((continuous_apply (v i)).comp continuous_subtype_val)⟩

def normalSimplex (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    C(Strings E k,Lists (GL E) k) :=
  ⟨fun x => ⟨fun i j => derivative (x.val.2 i j),
    fun i => by rw [x.property.identity i,derivative_unit],
    fun i j l => Units.ext (product_linear (x.property.product i j l))⟩,
    by fun_prop⟩

lemma natural (v : IX m → IX k) (x : Strings E k) :
    normalSimplex E m (restrictΓ E v x) = restrictG (GL E) v (normalSimplex E k x) := rfl

lemma normal_atVertex (x : E) (k : ℕ) :
    normalSimplex E k (atVertex x k) = neutral (GL E) k :=
  Subtype.ext (funext fun _ => funext fun _ => derivative_unit x)

end FiniteOrderTools.FiniteGerms
