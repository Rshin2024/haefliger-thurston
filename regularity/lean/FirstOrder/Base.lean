import FiniteDirect.TransportHomology
import FiniteDirect.StripBasic

/-! # Joint order-one transports approaching the identity in spatial derivative -/
noncomputable section
namespace HTFirst
open FiniteTransport Filter
open scoped ContDiff Topology
open FiniteOrderTools

scoped instance reg : FiniteDirect.Regularity := ⟨0⟩

abbrev Row (n k : ℕ) := FiniteTransport.Simplex n k
variable {n k m : ℕ} {I : Type}

def Bound (T : Row n k) (ε : ℝ) : Prop :=
  ∀ (a b : Δ k) (x : E n),
    ‖fderiv ℝ (T.val a b) x - ContinuousLinearMap.id ℝ (E n)‖ ≤ ε

def Decays (F : I → Row n k) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, Bound (F i) ε

abbrev Arr (n : ℕ) (I : Type) (k : ℕ) := {F : I → Row n k // Decays F}

def idle (n k : ℕ) : Row n k := by
  refine ⟨fun _ _ x => x,fun _ _ => rfl,fun _ _ _ _ => rfl,⟨0,fun _ _ _ _ => rfl⟩,?_⟩
  intro a b x
  exact ⟨Set.univ,Filter.univ_mem,fun z => z.2.2,
        contDiff_snd.snd.contDiffOn,fun _ _ _ _ => rfl⟩

theorem idle_bound (n k : ℕ) {ε : ℝ} (h : 0 ≤ ε) : Bound (idle n k) ε := by
  intro a b x
  change ‖fderiv ℝ id x - ContinuousLinearMap.id ℝ (E n)‖ ≤ ε
  rw [fderiv_id,sub_self,norm_zero]
  exact h

def base (n : ℕ) (I : Type) (k : ℕ) : Arr n I k :=
  ⟨fun _ => idle n k,fun _ h => Eventually.of_forall fun _ => idle_bound n k h.le⟩

def pull (u : Fin (m+1) → Fin (k+1)) (T : Arr n I k) : Arr n I m :=
  ⟨fun i => FiniteTransport.take u (T.val i), fun ε h =>
    (T.property ε h).mono fun _ hi a b x => hi (stdSimplex.map u a) (stdSimplex.map u b) x⟩

theorem pull_id (T : Arr n I k) : pull id T = T :=
  Subtype.ext (funext fun _ => FiniteTransport.identity _)

theorem pull_comp {l : ℕ} (u : Fin (m+1) → Fin (k+1))
    (v : Fin (l+1) → Fin (m+1)) (T : Arr n I k) :
    pull v (pull u T) = pull (u ∘ v) T :=
  Subtype.ext (funext fun _ => (FiniteTransport.composite _ _ _).symm)

theorem pull_base (u : Fin (m+1) → Fin (k+1)) : pull u (base n I k) = base n I m := rfl

theorem vertex (T : Arr n I 0) : T = base n I 0 := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext a b x
  have hu (p : Δ 0) (j : Fin 1) : p.val j = 1 := by
    rw [Subsingleton.elim j 0]
    simpa using p.property.2
  have hab : a = b := Subtype.ext (funext fun j => (hu a j).trans (hu b j).symm)
  rw [hab]
  exact (T.val i).property.identity b x

def obj (n : ℕ) (I : Type) : Strip.Obj where
  simplex := Arr n I
  pull := pull
  pull_id := pull_id
  pull_comp := pull_comp

end HTFirst
