import TransportExact

/-! Every simplex-category operator on the closed-simplex transport
model acts by pulling back both endpoints. This gives a second
verification of the integral result, at the level of simplicial sets. -/
noncomputable section
namespace SmoothTransport
open HaefligerThurston
open AffinePlot (Admits Point Plot Param)
open scoped ContDiff Topology Classical
open Filter
variable {n k : ℕ}

open CategoryTheory Simplicial
variable {j m : ℕ}

abbrev Simplex (n k : ℕ) := {T : Data n k // Valid T}

def equivalence (n k : ℕ) : Plot (E n) k ≃ Simplex n k where
  toFun x := ⟨transport x,valid x⟩
  invFun T := T.property.plot
  left_inv x := injective (transport_plot (valid x))
  right_inv T := Subtype.ext (transport_plot T.property)

def restrict (v : Fin (m+1) → Fin (k+1)) (T : Data n k) : Data n m :=
  fun a b => T (stdSimplex.map v a) (stdSimplex.map v b)

lemma compatible (x : Plot (E n) k) (v : Fin (m+1) → Fin (k+1)) :
    transport (x.pull (AffinePlot.corner ∘ v)) = restrict v (transport x) := by
  funext a b
  change Rapid.act (_ * _⁻¹) = _
  erw [x.pull_ratio,simplex_map,simplex_map]
  rfl

def take (v : Fin (m+1) → Fin (k+1)) (T : Simplex n k) : Simplex n m :=
  ⟨restrict v T.val,by
    obtain ⟨x,h⟩ := (valid_iff T.val).mp T.property
    rw [h,←compatible]
    exact valid _⟩

lemma identity (T : Simplex n k) : take id T = T := by
  apply Subtype.ext
  funext a b
  change T.val (stdSimplex.map id a) (stdSimplex.map id b) = _
  rw [stdSimplex.map_id_apply,stdSimplex.map_id_apply]

lemma composite (v : Fin (m+1) → Fin (k+1)) (w : Fin (j+1) → Fin (m+1)) (T : Simplex n k) :
    take (v ∘ w) T = take w (take v T) := by
  apply Subtype.ext
  funext a b
  change _ = T.val (stdSimplex.map v (stdSimplex.map w a)) (stdSimplex.map v (stdSimplex.map w b))
  rw [stdSimplex.map_comp_apply,stdSimplex.map_comp_apply]
  rfl

def simplicial (n : ℕ) : SSet.{0} where
  obj s := Simplex n s.unop.len
  map f := ↾fun T => take f.unop.toOrderHom T
  map_id s := ConcreteCategory.hom_ext _ _ (fun T => identity T)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro T
    exact composite f.unop.toOrderHom g.unop.toOrderHom T

def plotIso (n : ℕ) : PlotSpace n ≅ simplicial n :=
  NatIso.ofComponents (fun s => (equivalence n s.unop.len).toIso) (by
    intro s t f
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (compatible x f.unop.toOrderHom))

theorem vanishing (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    Limits.IsZero ((simplicial n).homology (ModuleCat.of ℤ ℤ) k) :=
  Limits.IsZero.of_iso (plot_vanishing n k hk hkn)
    ((SSet.homologyFunctor (ModuleCat.of ℤ ℤ) k).mapIso (plotIso n).symm)

end SmoothTransport
