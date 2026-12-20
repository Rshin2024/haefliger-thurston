import ReindexSeam

/-! Joint agreement off a region transfers to any larger region
containing its image at every retained slot. -/
noncomputable section
namespace HaefligerThurston.Receipt
open Rapid Filter Real Set Metric ThinArray ThinArray.Slit
open scoped Classical ContDiff RealInnerProductSpace
open AffinePlot (Point last)
open Placement.Linear (Relabel)
variable {I J K E F : Type} {a : Weight I} {b : Weight J}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ}

namespace Reindex
variable (f : Reindex a b) {w : Witness a}

variable {f} {x x' : I → Point n → E → E} {y y' : J → Point n → E → E}
    [CompleteSpace E] {C : I → Set (E × E)} {D : J → Set (E × E)}
    {L : (seamed a C).Plot n}

lemma Sends.physical {M : Medium a E} {N : Medium b E}
    {p q : M.Plot n} {r s : N.Plot n}
    (k : f.Sends x y) (l : f.Sends x' y')
    (h : Represents (fun t => (p.val t).val) x)
    (g : Represents (fun t => (q.val t).val) x')
    (u : Represents (fun t => (r.val t).val) y)
    (v : Represents (fun t => (s.val t).val) y')
    {U : Region a E} {V : Region b E}
    (e : ∀ w R, 0 ≤ R → ∀ i j, f.idx j = some i → U.zone w R i ⊆ V.zone (f.lift w) R j)
    (d : Physical U p q) : Physical V r s := by
  obtain ⟨_,_,h₁,h₂,w,R,r₀,m⟩ := d
  refine ⟨y,y',u,v,f.lift w,R,r₀,?_⟩
  filter_upwards [f.transfer (h.uniform h₁),f.transfer (g.uniform h₂),f.transfer m] with j a b c
  intro t z hz
  cases hj : f.idx j with
  | none => rw [k.miss hj,l.miss hj]
  | some i =>
    rw [k.hit hj,l.hit hj,a i hj t,b i hj t]
    exact c _ hj t z (fun r => hz (e w R r₀ _ _ hj r))

end Reindex
end HaefligerThurston.Receipt
