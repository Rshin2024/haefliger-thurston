import PlaceLists

/-!
# A finite relative repair in the smooth array model

The selected isotopies are the identity except on a finite set of slots.
Their endpoints preserve every previously fitting strip. In addition,
they can fix a second prescribed list of fitting simplices pointwise.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid Shifts ThinArray AffinePlot Filter Set Metric Real

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Weight I} {n m : ℕ} {r : I → ℝ}

def Nonexp (g : Diff (ℝ × E)) := ∀ z : ℝ × E, |(g • z).1| ≤ |z.1|

lemma fixes_transport {g : Diff E} {U V : Set E} (h : MapsTo (act g) U V)
    {σ : Plot E n} (hσ : ∀ t, Fixes U (σ.val t)) :
    ∀ t, Fixes V ((Stairs.transport g σ).val t) := by
  intro t
  rw [Stairs.transport_apply]
  exact fixes_le (hσ t).image h.image_subset

lemma fixed_transport {g : Diff E} {U : Set E} (h : ∀ z ∈ U, g • z = z)
    {σ : Plot E n} (hσ : ∀ t, Fixes U (σ.val t)) : Stairs.transport g σ = σ := by
  apply Plot.ext
  intro t
  rw [Stairs.transport_apply]
  apply Subtype.ext
  have e := Region.agree_conj (x:=(1:Equiv.Perm E)) (y:=g.val) (z:=(σ.val t).val) h (hσ t)
  rw [one_mul,inv_one,mul_one] at e
  exact e.symm

lemma nonexp_fit {g : Diff (ℝ × E)} (h : Nonexp g)
    {σ : Plot (ℝ × E) n} {b : ℝ} (hσ : ∀ t, Fixes (strip E b) (σ.val t)) :
    ∀ t, Fixes (strip E b) ((Stairs.transport g σ).val t) :=
  fixes_transport (fun z hz => (h z).trans (show |z.1| ≤ b from hz)) hσ

variable [FiniteDimensional ℝ E]

lemma fits_trajectory {p : I → ℝ → Diff (ℝ × E)} (k : Trajectory a p)
    (h : ∀ i, Nonexp (p i 1)) {x : Simplex a ℝ E n} (hx : Fits r x) :
    Fits r (k.action.f x) := by
  intro i
  obtain ⟨b,hb,hr,hx⟩ := hx i
  refine ⟨b,hb,hr,?_⟩
  rw [k.action_val]
  exact nonexp_fit (h i) hx

theorem repair_list (hr : Window a r) (l : List (Simplex a ℝ E n))
    (s : List (Simplex a ℝ E m)) (hs : ∀ x ∈ s, Fits r x) :
    ∃ (p : I → ℝ → Diff (ℝ × E)) (k : Trajectory a p),
      (∀ i, Nonexp (p i 1)) ∧ (∀ x ∈ l, Fits r (k.action.f x)) ∧
      ∀ y ∈ s, k.action.f y = y := by
  obtain ⟨L,hL,hl⟩ := list_bound l
  let ready := fun i => ∀ x ∈ l, FitsAt r x i
  have sel (i : I) :
      ∃ (p : ℝ → Diff (ℝ × E)) (R : ℝ), Isotopy (p 1) p R ∧
        (ready i → p = fun _ => 1) ∧ Nonexp (p 1) ∧
        (∀ x ∈ l, ∃ b : ℝ, 0 < b ∧ b < r i ∧
          ∀ t, Fixes (strip E b) ((Stairs.transport (p 1) (x.val i)).val t)) ∧
        ∀ y ∈ s, Stairs.transport (p 1) (y.val i) = y.val i := by
    by_cases h : ready i
    · have id (σ : Plot (ℝ × E) n) : Stairs.transport 1 σ = σ :=
        fixed_transport (U:=univ) (fun _ _ => rfl) (fun _ _ he => (he trivial).elim)
      refine ⟨fun _ => 1,0,Isotopy.one _,fun _ => rfl,fun _ => le_rfl,?_,?_⟩
      · intro x hx
        rw [id]
        exact h x hx
      · exact fun _ _ => fixed_transport (U:=univ) (fun _ _ => rfl)
          (fun _ _ he => (he trivial).elim)
    obtain ⟨b,hb,hb',hfix⟩ := fits_list_at hr.positive hs i
    let c := (b+r i)/2
    have hc : b < c := by unfold c;linarith
    have hc' : c < r i := by unfold c;linarith
    obtain ⟨g,hg,hsh⟩ := narrow E hb hc hL
    obtain ⟨p,R,hp⟩ := hg.iso
    have hp₁ := hp.finish 1 le_rfl
    refine ⟨p,R,hp₁.symm ▸ hp,fun e => (h e).elim,?_,?_,?_⟩
    · rw [hp₁]
      exact hg.width
    · intro x hx
      refine ⟨c,hb.trans hc,hc',?_⟩
      rw [hp₁]
      exact fixes_transport (fun z hz => hsh z (mem_closedBall_zero_iff.mp hz)) (hl _ hx i)
    · intro y hy
      rw [hp₁]
      exact fixed_transport hg.fixed (hfix y hy)
  choose p R hp he hn hfit hid using sel
  have h₀ : ∀ᶠ i in cofinite, p i = fun _ => 1 :=
    (hr.common l).mono fun i hi => he i hi
  let k : Trajectory a p := Trajectory.finite hp h₀
  refine ⟨p,k,hn,?_,?_⟩
  · intro x hx i
    obtain ⟨b,hb,hb',ht⟩ := hfit i x hx
    refine ⟨b,hb,hb',?_⟩
    rw [k.action_val]
    exact ht
  · intro y hy
    exact Simplex.ext (fun i => (k.action_val y i).trans (hid i y hy))

end HaefligerThurston.Placement.Linear
