import PlaceAligned

/-!
# Two geometric realizations of an address change

The ordinary target uses an isotopy on a single row. The simultaneous
target uses the jointly rapid isotopy of every row, with the original
outer witness. Both realizations identify the matching endpoints.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray AffinePlot Set Metric Filter Real Refinement
open Assembly.Address

variable {S : Type} {I : S → Type} {a : ∀ s, Addresses (I s)}
  {A : Weight (All I)} {L D : S → ℝ} {R T : Phases a} {h : Schedule a A.val L D}
  {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

structure Mode (h : Schedule a A.val L D) (F P : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (N : Model) where
  read : ∀ R : Phases a, Reader (phase h R) (copyWeight h R) F P N
  advance : ∀ K : ℝ, ∀ hk : 1 ≤ K, ∀ c : ℝ, ∃ g : Model.Map N N, Nonempty (Track g) ∧
    ∀ {n : ℕ} {R : Phases a} (σ : Simplex A ℝ (F × P) n) (τ : Fitted h R F P K n),
      τ.family = Placement.replicate h R σ →
      ∀ U : Set (All I × ℕ), U ⊆ Assembly.Route.start (Phases.len R) →
      (∀ u ∈ U, Phases.delta R u = c) →
      g.f ((read R).read hk (Resident.mask (occupiedSet R U) τ)) =
        (read R).read hk (Resident.mask (occupiedSet R (Assembly.Address.next '' U)) τ)
  same : ∀ {K H : ℝ} (hk : 1 ≤ K) (hl : 1 ≤ H) {n : ℕ} {R T : Phases a}
    (σ : Simplex A ℝ (F × P) n) (τ : Fitted h R F P K n) (ν : Fitted h T F P H n),
    τ.family = Placement.replicate h R σ → ν.family = Placement.replicate h T σ →
    ∀ u v : All I → ℕ, (∀ i, u i ≤ Phases.len R i) → (∀ i, v i ≤ Phases.len T i) →
    (∀ i, Phases.pos R i (u i) = Phases.pos T i (v i)) →
    (read R).read hk (atPosition u τ) = (read T).read hl (atPosition v ν)

def oneRow (h : Schedule a A.val L D) (o : S) :
    Mode h F P (ordinary (Placement.Space F P)) where
  read R := ordinaryReader (phase_suitable h R) o
  advance K hk c := by
    obtain ⟨g,⟨p,r,hp⟩,he⟩ := single_move F P K (L o) c (h.middle o)
    refine ⟨conjugate g,⟨ordinaryTrack hp⟩,?_⟩
    intro n R σ τ hτ U hU e
    exact plot_step hk hτ hU e he
  same hk hl _ _ _ _ _ _ ht hv _ _ hu hv' he := endpoints_equal hk hl ht hv hu hv' he o

variable {b : Weight S} {w : Witness b}

def rows (h : Schedule a A.val L D) (e : w.val = L) (hd : Assembly.Rates.Dominates D L) :
    Mode h F P (family b (ℝ × F) P) where
  read R := simultaneousReader (phase_suitable h R) e
  advance K hk c := by
    have ht : Tendsto L cofinite atTop := e ▸ w.diverge
    obtain ⟨p,hp⟩ := journey F P K c h.lower h.middle ht hd
    have hh : Journey w.val D K c p := by rw [e];exact hp
    let k := from_journey hh
    refine ⟨k.action,⟨k.track⟩,?_⟩
    intro n R σ τ hτ U hU he
    let x := Resident.mask (occupiedSet R U) τ
    let y := Resident.mask (occupiedSet R (Assembly.Address.next '' U)) τ
    change k.action.f (x.placed (phase_suitable h R) hk e) =
      y.placed (phase_suitable h R) hk e
    apply Simplex.ext
    intro i
    rw [k.action_val]
    apply Plot.ext
    intro t
    have hs : Stairs.transport (p i 1) (x.output (phase_suitable h R) hk i) =
        y.output (phase_suitable h R) hk i := plot_step hk hτ hU he (hp.endRule i)
    rw [Stairs.transport_apply]
    change linearChange (regroup F P) (p i 1) *
        linearChange (regroup F P) ((x.output _ hk i).val t) *
        (linearChange (regroup F P) (p i 1))⁻¹ =
      linearChange (regroup F P) ((y.output _ hk i).val t)
    rw [← hs,Stairs.transport_apply,map_mul,map_mul,map_inv]
  same hk hl _ _ _ _ _ _ ht hv _ _ hu hv' he := by
    apply Simplex.ext
    intro i
    apply Plot.ext
    intro t
    exact congrArg (fun z => linearChange (regroup F P) (Plot.val z t))
      (endpoints_equal hk hl ht hv hu hv' he i)

end HaefligerThurston.Placement.Linear
