import FiniteDirect.Cylinder

/-!
# Relative recovery at both ends of a cylinder

The two systems of boundary charts can have different numbers of labels.
The ambient time coordinate is differentiated together with the remaining
parameters, as required for the simplices of the integral prism.
-/
noncomputable section
namespace FiniteDirect.Recovery.Cylinder

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter
open scoped Topology ContDiff unitInterval
variable [FiniteDirect.Regularity] {n m k l : ℕ}

abbrev X (k : ℕ) := I × Edge k
abbrev Space (k : ℕ) := ℝ × Parameters (k+1)
abbrev Family (n k : ℕ) := Bool → Fin (k+2) → Cell n k
abbrev CV (n k : ℕ) := Space k × Model n → Model n

def level (c : Bool) : I := if c then 1 else 0
def inc (c : Bool) : C(Edge k,X k) := ⟨fun x => (level c,x),continuous_const.prodMk continuous_id⟩
def coord (x : X k) : Space k := (x.1.val,x.2.val.val)
def endview (φ : CV n k) (c : Bool) : View n k :=
  fun p => φ (((level c).val,p.1),p.2)

omit [FiniteDirect.Regularity] in
theorem coord_cont (k : ℕ) : Continuous (coord (k:=k)) :=
  continuous_fst.subtype_val.prodMk continuous_snd.subtype_val.subtype_val

omit [FiniteDirect.Regularity] in
theorem coord_inj (k : ℕ) : Function.Injective (coord (k:=k)) :=
  fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (Subtype.ext (Subtype.ext (congrArg Prod.snd h)))

structure Match (c : Bool) (d : FramedCover n m (Edge k)) (D : FramedCover n l (X k)) where
  pick : IX l → Edge k → IX m
  active : ∀ a x, inc c x ∈ D.U a → x ∈ d.U (pick a x)
  locally : ∀ a x, inc c x ∈ D.U a → ∀ᶠ y in 𝓝 x, pick a y = pick a x
  value : ∀ a x, inc c x ∈ D.U a → D.v a (inc c x) = d.v (pick a x) x
  frame : ∀ a x, inc c x ∈ D.U a → D.M a (inc c x) = d.M (pick a x) x
  arrow : ∀ a b x, inc c x ∈ D.U a → inc c x ∈ D.U b →
    D.a a b (inc c x) = d.a (pick a x) (pick b x) x

structure Lift (u : Family n k) (d : FramedCover n m (X k)) (b : Buffer d) where
  φ : IX m → CV n k
  smooth : ∀ a, ContDiff ℝ FiniteDirect.order (φ a)
  reads : ∀ c a x, inc c x ∈ b.L a → Reads (u c) (endview (φ a) c) x
  value : ∀ c a x, inc c x ∈ b.L a → φ a (coord (inc c x),0) = d.v a (inc c x)
  frame : ∀ c a x, inc c x ∈ b.L a →
    fderiv ℝ (fun z => φ a (coord (inc c x),z)) 0 = (d.M a (inc c x)).val
  change : ∀ c a b' x, inc c x ∈ b.L a → inc c x ∈ b.L b' →
    ∀ g : Chart (Model n), Shows (d.pull (inc c)) a b' g x →
      ∀ᶠ p : Edge k × Model n in 𝓝 (x,0),
        φ a (coord (inc c p.1),p.2) ∈ g.map.source ∧
        g.map (φ a (coord (inc c p.1),p.2)) = φ b' (coord (inc c p.1),p.2)

structure Sheet (u : Family n k) {d : FramedCover n m (X k)} {b : Buffer d}
    (D : Registry b) where
  F : Space k × Model n → Param n m
  smooth : ContDiff ℝ FiniteDirect.order F
  allowed : ∀ x : X k, ∀ z, b.Permitted x (F (coord x,z))
  good : ∀ x : X k, Good D x (F (coord x,0))
    (fderiv ℝ (fun z => F (coord x,z)) 0)
  reads : ∀ c a x, inc c x ∈ interior (b.L a) →
    Reads (u c) (endview ((D.patch (inc c x)).read a ∘ F) c) x

end FiniteDirect.Recovery.Cylinder
