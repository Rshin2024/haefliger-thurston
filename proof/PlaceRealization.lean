import PlaceMode

/-!
# Realization of the address sweep in integral smooth chains

A single bound for all the copies of the cycle gives a single motion
of each color. The transport assertion is equality in the target
chain group, before taking homology classes.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear.Mode
open Rapid ThinArray AffinePlot Set Metric Filter Real Refinement
open Assembly.Address

variable {S : Type} {I : S → Type} {a : ∀ s, Addresses (I s)}
    {A : Weight (All I)} {L D : S → ℝ} {R T : Phases a} {h : Schedule a A.val L D}
    {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {n p : ℕ} {K : ℝ} {N : Model} (M : Mode h F P N)

def deposit (R : Phases a) (U : Set (All I × ℕ)) :
    (Linear.family A ℝ (F × P)).A →+ N.A :=
  (M.read R).linear.comp ((mask (copyWeight h R) ℝ (F × P) (occupiedSet R U)).linear.comp
    (duplicate h R F P).linear)

lemma deposit_red (R : Phases a) (U : Set (All I × ℕ))
    (x : (Linear.family A ℝ (F × P)).obj n) :
    M.deposit R U (Model.red x) =
      Model.red ((M.read R).value (Simplex.mask (occupiedSet R U) (Placement.replicate h R x))) := by
  rw [deposit,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Model.Map.linear_red,
    Model.Map.linear_red,Reader.linear_red]
  rfl

lemma deposit_fitted (hk : 1 ≤ K) (U : Set (All I × ℕ))
    (x : (Linear.family A ℝ (F × P)).obj n) (hx : Fits (gap a) x)
    (τ : Fitted h R F P K n) (he : τ.family = Placement.replicate h R x) :
    M.deposit R U (Model.red x) =
      Model.red ((M.read R).read hk (Resident.mask (occupiedSet R U) τ)) := by
  rw [M.deposit_red]
  have hs : Fits (phase h R).radius τ.family := by rw [he];exact duplicate_fits hx
  have e := (M.read R).value_eq hk (Resident.mask (occupiedSet R U) τ)
    (hs.mask (occupiedSet R U))
  rw [← he]
  exact congrArg Model.red e

def step (hk : 1 ≤ K) (c : ℝ) : Model.Map N N := (M.advance K hk c).choose

def stepMotion (hk : 1 ≤ K) (c : ℝ) (p : ℕ) : Assembly.Motion N.complex (p+1) :=
  ((M.advance K hk c).choose_spec.1.some).motion p

lemma transport (hk : 1 ≤ K) {c : ℝ} (U : Set (All I × ℕ))
    (hu : U ⊆ Assembly.Route.start (Phases.len R))
    (hc : ∀ u ∈ U, Phases.delta R u = c)
    {l : List ((Linear.family A ℝ (F × P)).obj n)}
    (hl : ∀ σ ∈ l, Fits (gap a) σ ∧ BoundedCopies h K σ)
    {z : (Linear.family A ℝ (F × P)).A} (hz : z ∈ span l) :
    (M.step hk c).linear (M.deposit R U z) = M.deposit R (Assembly.Address.next '' U) z := by
  apply eq_of_span (f:=(M.step hk c).linear.comp (M.deposit R U)) _ hz
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨τ,he⟩ := (hl x hx).2 R
  rw [AddMonoidHom.comp_apply,M.deposit_fitted hk _ x (hl x hx).1 τ he,
    M.deposit_fitted hk _ x (hl x hx).1 τ he,Model.Map.linear_red]
  exact congrArg Model.red ((M.advance K hk c).choose_spec.2 x τ he U hu hc)

def realization (R : Phases a) (low : Lower (copyWeight h R) ℝ (F × P) (p+1))
    (z : (initialDomain a A F P).C.cycles (p+1)) :
    Realization R N.complex (p+1) := by
  let data := simultaneous_labels h (n:=p+1) (F:=F) (P:=P) (z:=z.val) z.property.1
  let K := data.choose
  have hk : 1 ≤ K := data.choose_spec.choose_spec.1
  refine {
    V := (Linear.family (copyWeight h R) ℝ (F × P)).A
    X := (phaseDomain h R F P).C
    masks := phaseMasks h R F P
    product := phase_detect low
    pack := (M.read R).chain
    z := (copyChain h R F P).cyc _ z
    action := fun k => M.stepMotion hk (Phase.translation k) p
    transport := ?_ }
  intro k U hu hc
  exact M.transport hk U hu hc data.choose_spec.choose_spec.2.1 data.choose_spec.choose_spec.2.2

lemma realization_slice (R : Phases a) (low : Lower (copyWeight h R) ℝ (F × P) (p+1))
    (z : (initialDomain a A F P).C.cycles (p+1)) (u : All I → ℕ) :
    ((M.realization R low z).slice u).val = M.deposit R (Linear.slice u) z.val := rfl

end HaefligerThurston.Placement.Linear.Mode
