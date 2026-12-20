import Family.GCenter
import Family.GManyRelation
import Family.GSingular
import Disproof.GShellSum

/-! # Finite lists of compatible shells detect independence in singular homology -/
noncomputable section
namespace HTFamily.G
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open FiniteTransport.Box FiniteDirect.Recovery HTNegative.Reverse

abbrev Shell [FiniteDirect.Regularity] (n k : ℕ) :=
  {u : Fin (k+3) → FiniteDirect.Recovery.Cell n (k+1) // FiniteDirect.Recovery.Matches u}

def Reflects [FiniteDirect.Regularity] (n k : ℕ) : Prop :=
  ∃ Φ : Shell n k → (Above.sing (Framed n)).Ch (k+1),
    (∀ u, (Above.sing (Framed n)).d k (Φ u) = 0) ∧
    ∀ (ι : Type) [Fintype ι] (u : ι → Shell n k) (a : ι → ℤ),
      (∃ w : (Above.sing (Framed n)).Ch (k+2),
        (Above.sing (Framed n)).d (k+1) w = ∑ i, a i • Φ (u i)) →
      ∃ w : (obj (center n)).Ch (k+2),
        (obj (center n)).d (k+1) w = ∑ i, a i • shell (u i).val

theorem many_from_shell [FiniteDirect.Regularity] {n k : ℕ}
    (h : ManyCycles (obj (center n)) k)
    (lower : ∀ j ≤ k, FiniteDirect.Recovery.Fill n j)
    (reflect : Reflects n k) :
    ManyCycles (Above.sing (Framed n)) k := by
  obtain ⟨Φ,hΦ,hR⟩ := reflect
  obtain ⟨c,_,hc⟩ := FiniteDirect.Recovery.Cone.operators (n:=n) (k:=k) lower
  let data (t : FiniteDirect.Recovery.Cell n (k+1)) : Shell n k :=
    ⟨FiniteDirect.Recovery.Cone.faces c t,(hc t).matches⟩
  apply lift_many h (fun t => Φ (data t)) (fun t => hΦ (data t))
  intro ι _ g a b hz
  obtain ⟨w, hw⟩ := hR ι (data ∘ g) a b
  refine ⟨w,hw.trans ?_⟩
  let X := obj (center n)
  let L : X.Ch (k+1) →ₗ[ℤ] X.Ch (k+1) :=
    Finsupp.linearCombination ℤ (fun t => shell (data t).val)
  have gen (x : X.simplex (k+1)) : L (X.gen x) = shell (data x).val := by
    simp only [L, Strip.Obj.gen,Finsupp.linearCombination_single,one_smul]
  have e : L (∑ i, a i • X.gen (g i)) = ∑ i, a i • X.gen (g i) :=
    shell_sum c _ hz
  rw [map_sum] at e
  simp only [map_zsmul,gen] at e
  exact e

theorem independent_singular {d : ℕ} [NeZero d] (h : Many.IndependentFamily d)
    (reflect : @Reflects (reg d) (2*d) (2*d+1)) :
    ∃ v : (ℕ → Bool) →
      ↥((TopCat.toSSet.obj (TopCat.of (@Framed (reg d) (2*d)))).homology
        (ModuleCat.of ℤ ℤ) (2*d+2)), LinearIndependent ℤ v := by
  let _ := reg d
  exact singular_many (many_from_shell (origin_cycles h) (filling_range (origin d)) reflect)

end HTFamily.G
