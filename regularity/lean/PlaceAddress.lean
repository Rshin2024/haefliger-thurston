import PlaceRealization

/-!
# Address invariance in integral homology

The target can be either an ordinary smooth plot complex or a thin
array complex. The input cycles have no bound on the number of copies
per path. The only homology hypothesis is the lower product range on
the original and copied arrays.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray AffinePlot Set Metric Filter Real Refinement
open Assembly.Address

variable {S : Type} {I : S → Type} {a : ∀ s, Addresses (I s)}
    {A : Weight (All I)} {L D : S → ℝ} {R T : Phases a} {h : Schedule a A.val L D}
    {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {p : ℕ} {N : Model}

lemma initial_window (h : Schedule a A.val L D) : Window A (gap a) := by
  refine ⟨gap_pos a,?_⟩
  have he := (Assembly.Rates.Cost.constant A.val 2 (by norm_num)).mul
    h.cost.radius_cost (fun _ => div_nonneg zero_le_one (radius_pos _).le)
  apply he.smaller
  intro i
  change 1 / (radius _ / 2) ≤ 2 * (1 / radius _)
  rw [div_div_eq_mul_div,one_mul,mul_one_div]

def recovery (h : Schedule a A.val L D) (low : Lower A ℝ (F × P) (p+1)) :
    (initialDomain a A F P).C.H (p+1) ≃+ (slots A ℝ (F × P)).Q.H (p+1) :=
  (region_iso (initial_window h) (F × P) p).trans (family_comparison low)

namespace Mode

variable (M : Mode h F P N)

theorem coherent (r : Lower (copyWeight h R) ℝ (F × P) (p+1))
    (s : Lower (copyWeight h T) ℝ (F × P) (p+1)) (z : (initialDomain a A F P).C.cycles (p+1))
    (u v : All I → ℕ) (hu : ∀ i, u i ≤ Phases.len R i) (hv : ∀ i, v i ≤ Phases.len T i) :
    Coherent (M.realization R r z) (M.realization T s z) u v := by
  intro e
  apply Subtype.ext
  rw [M.realization_slice,M.realization_slice]
  obtain ⟨K,l,hk,hl,he⟩ := simultaneous_labels h (n:=p+1) (F:=F) (P:=P) (z:=z.val) z.property.1
  apply eq_of_span _ he
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨τ,hτ⟩ := (hl x hx).2 R
  obtain ⟨ν,hν⟩ := (hl x hx).2 T
  rw [M.deposit_fitted hk _ x (hl x hx).1 τ hτ,
    M.deposit_fitted hk _ x (hl x hx).1 ν hν]
  exact congrArg Model.red (M.same hk hk x τ ν hτ hν u v hu hv e)

def endpoint (R : Phases a) :
    Assembly.ChainMap (initialDomain a A F P).C N.complex :=
  (M.read R).chain.comp (((phaseMasks h R F P).cut (slice (fun _ => 0))).comp (copyChain h R F P))

def value (R : Phases a) (low : Lower A ℝ (F × P) (p+1)) :
    (slots A ℝ (F × P)).Q.H (p+1) →+ N.complex.H (p+1) :=
  ((M.endpoint R).map (p+1)).comp (recovery h low).symm.toAddMonoidHom

theorem endpoints (low : ∀ R : Phases a, Lower (copyWeight h R) ℝ (F × P) (p+1)) :
    (M.endpoint (fun s => (a s).enter)).map (p+1) =
      (M.endpoint (fun s => (a s).leave)).map (p+1) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := (initialDomain a A F P).C.cls_surj _ x
  let R : Phases a := fun s => (a s).enter
  let T : Phases a := fun s => (a s).middle
  let U : Phases a := fun s => (a s).leave
  exact change_address a (M.realization R (low R) z) (M.realization T (low T) z)
    (M.realization U (low U) z)
    (M.coherent _ _ z _ _ (fun _ => le_rfl) (fun _ => Nat.zero_le _))
    (M.coherent _ _ z _ _ (fun _ => le_rfl) (fun _ => le_rfl))

theorem address_invariance (low : Lower A ℝ (F × P) (p+1))
    (copies : ∀ R : Phases a, Lower (copyWeight h R) ℝ (F × P) (p+1)) :
    M.value (fun s => (a s).enter) low = M.value (fun s => (a s).leave) low := by
  rw [value,value,M.endpoints copies]

end Mode
end HaefligerThurston.Placement.Linear
