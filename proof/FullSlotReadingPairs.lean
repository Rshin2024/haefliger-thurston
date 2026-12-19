import FullSlotReading

/-!
# Actual palette equations imply simultaneous normalized membership

Each observation is a tuple of normalized plots on the colors it
retains. The signed equality may be given independently at each slot
and for each observation, with arbitrary repetitions.
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Graph Graph.Color
variable {ι I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m b : ℕ}
  {X : Stage ι I} {a : Weight I} {W : Witness a} {K : I → Slot.Chart ι X.N b}
  {s : I → ℝ} {A : ℕ → ℝ} {P Q : U → I → Palette ι (Set ι) (Fin (n+1))}
  (H : Boxes.Uniform X.tag K)

def retains : Option X.selectedAxis → Set ι → Prop
  | none => fun c => c ≠ ∅
  | some j => fun c => j.val ∉ c

def observationAt (o : Option X.selectedAxis) (p : Palette ι (Set ι) (Fin (n+1))) :=
  fun c : {c // retains o c} => normalizeAt (plots p c.val)

omit [DecidableEq ι] [Nonempty ι] in
lemma observation_eq {o : Option X.selectedAxis} {p q : Palette ι (Set ι) (Fin (n+1))} :
    observationAt o p = observationAt o q ↔
      ∀ c, retains o c → Color.Equivalent (plots p c) (plots q c) :=
  ⟨fun h c hc => congrFun h ⟨c,hc⟩,fun h => funext fun c => h c.val c.property⟩

theorem read_uniform (u : ∀ k, Reading W s A K (P k)) (v : ∀ k, Reading W s A K (Q k))
    (hv : ∀ i, (K i).axis.vector ∈ X.axes i) :
    (X.splicing a).Uniform (X.full a).tests
      (fun k => X.read H (u k)) (fun k => X.read H (v k))
      (fun o i k l => observationAt o (P k i) = observationAt o (Q l i)) := by
  rintro S (_|j) k l e
  · exact read_compact H (u k) (v l) hv S (fun i hi => observation_eq.mp (e i hi))
  exact read_sheet H (u k) (v l) j S (fun i hi => observation_eq.mp (e i hi))

variable [Fintype U]

def balances (X : Stage ι I) (P Q : U → I → Palette ι (Set ι) (Fin (n+1))) :=
  ∀ i (o : Option X.selectedAxis),
      ∑ k, FreeAbelianGroup.of (observationAt o (P k i)) =
      ∑ k, FreeAbelianGroup.of (observationAt o (Q k i))

omit [DecidableEq ι] [Nonempty ι] in
lemma matching (e : X.balances P Q) (i : I) (o : Option X.selectedAxis) :
    ∃ σ : Equiv.Perm U, ∀ k, observationAt o (P k i) = observationAt o (Q (σ k) i) :=
  Assembly.Pairing.permutation _ _ (e i o)

def signedReading (u : ∀ k, Reading W s A K (P k)) (v : ∀ k, Reading W s A K (Q k)) :=
  FiniteSlot.signed (X.modelOf a) (fun k => X.read H (u k)) (fun k => X.read H (v k))

theorem simultaneous_parts (u : ∀ k, Reading W s A K (P k)) (v : ∀ k, Reading W s A K (Q k))
    (hv : ∀ i, (K i).axis.vector ∈ X.axes i) (e : X.balances P Q) :
    Assembly.Split (fun S => ((X.splicing a).mask S).linear (signedReading H u v) ∈
      (X.full a).tests.observed.fit n) :=
  (X.splicing a).paired _ _ _ (read_uniform H u v hv) (matching e)

theorem simultaneous_normalized (u : ∀ k, Reading W s A K (P k)) (v : ∀ k, Reading W s A K (Q k))
    (hv : ∀ i, (K i).axis.vector ∈ X.axes i) (e : X.balances P Q) :
    (X.full a).evaluate (_root_.HaefligerThurston.Vertical.project (X.modelOf a)
      (signedReading H u v)) ∈ (X.signedSlots a).Q.chain n :=
  FiniteSlot.Splicing.projected (X.respects_compact a) (X.respects_sheet a)
    _ _ (read_uniform H u v hv) (matching e)

end HaefligerThurston.Fourier.Vertical.Stage
