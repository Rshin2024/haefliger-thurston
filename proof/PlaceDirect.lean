import PlaceAddress

/-!
# Matching each sweep endpoint to a direct placement

The first slice of any phase selects exactly one physical address
per source label. This agrees with the corresponding single-copy
placement independently of all auxiliary cutoff choices.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray AffinePlot Set Metric Filter Real Refinement
open Assembly.Address

variable {S : Type} {I : S → Type} {a : ∀ s, Addresses (I s)}
    {A : Weight (All I)} {L D : S → ℝ} {R : Phases a} {h : Schedule a A.val L D}
    {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {n p : ℕ} {N : Model}

def firstCopy (R : Phases a) (i : All I) : Nodes R := ⟨(i,0),Nat.zero_le _⟩

def direct (h : Schedule a A.val L D) (R : Phases a) : Plan (All I) S where
  owner := Sigma.fst
  A := A.val
  L := L
  D := D
  q i := Phases.pos R i 0
  radius := gap a
  area i := (phase h R).area (firstCopy R i)
  nonneg := h.cost.positive
  lower := h.lower
  middle := h.middle
  floor := h.floor
  cap := h.cap
  growth := h.cost.growth
  positions := (phase h R).positions.along (firstCopy R) (fun _ => le_rfl)
  small i := (gap_small a i).trans (by norm_num)
  fit i := (phase h R).fit (firstCopy R i)
  apart i j e hn := (phase h R).apart (firstCopy R i) (firstCopy R j) e
    (fun k => hn (congrArg Assembly.Rates.Copies.source k))

lemma direct_suitable (h : Schedule a A.val L D) (R : Phases a) : (direct h R).Suitable A :=
  ⟨rfl,gap_pos a,(initial_window h).cost⟩

lemma direct_old (h : Schedule a A.val L D) (i : All I) :
    (direct h (fun s => (a s).enter)).q i = (address a i : ℝ) :=
  (a i.1).from_old i.2

lemma direct_new (h : Schedule a A.val L D) (i : All I) :
    (direct h (fun s => (a s).leave)).q i = (destination a i : ℝ) :=
  (a i.1).to_new i.2

def copies {K : ℝ} (σ : Resident (direct h R) A F P K n) : Fitted h R F P K n where
  family := Placement.replicate h R σ.family
  fit i t := σ.fit i.source t

lemma direct_plot {K : ℝ} (hk : 1 ≤ K) (σ : Resident (direct h R) A F P K n) (o : S) :
    (atPosition (fun _ => 0) (copies σ)).output (phase_suitable h R) hk o =
      σ.output (direct_suitable h R) hk o := by
  apply Plot.ext_smul
  intro t x
  let f := ((atPosition (fun _ => 0) (copies σ)).output (phase_suitable h R) hk o).val t
  let g := (σ.output (direct_suitable h R) hk o).val t
  have e (y) (hy : x ≠ y) : act f x = y ↔ act g x = y := by
    have he := slice_graph hk (τ:=copies σ) (σ:=σ.family) rfl (u:=fun _ => 0)
      (fun _ => Nat.zero_le _) o t x y hy
    exact he.trans (Plan.gather_graph hk (σ.sample (direct_suitable h R) t) o x y hy).symm
  by_cases a : x = act f x
  · by_cases b : x = act g x
    · exact a.symm.trans b
    · exact (e _ b).mpr rfl
  · exact ((e _ a).mp rfl).symm

theorem direct_value (M : Mode h F P N) (R : Phases a)
    (reader : Reader (direct h R) A F P N)
    (he : ∀ {K : ℝ} {n : ℕ} (hk : 1 ≤ K) (σ : Resident (direct h R) A F P K n),
      (M.read R).read hk (atPosition (fun _ => 0) (copies σ)) = reader.read hk σ)
    (low : Lower A ℝ (F × P) (p+1)) :
    M.value R low = (reader.packing (direct_suitable h R) low).value := by
  have e : (M.endpoint R).map (p+1) = reader.chain.map (p+1) := by
    apply AddMonoidHom.ext
    intro z
    obtain ⟨w,rfl⟩ := (initialDomain a A F P).C.cls_surj _ z
    erw [Assembly.ChainMap.map_cls,Assembly.ChainMap.map_cls]
    apply congrArg (N.complex.cls _)
    apply Subtype.ext
    change M.deposit R (slice (fun _ => 0)) w.val = reader.linear w.val
    apply eq_of_span _ (show w.val ∈ (initialDomain a A F P).fit (p+1) from w.property.1)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨K,hk,σ,hσ⟩ := resident_exists (B:=direct h R) hx
    subst x
    rw [M.deposit_fitted hk _ σ.family hx (copies σ) rfl,Reader.linear_red,reader.value_eq hk σ hx]
    exact congrArg Model.red (he hk σ)
  rw [Mode.value,e]
  rfl

end HaefligerThurston.Placement.Linear
