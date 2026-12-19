import PlaceTransport

/-!
# The transport rule along every address phase

The same target conjugation works for every subset of steps of the
specified color. The two masks use exactly the source and successor
indices of the assembly sweep.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Set Metric Real Assembly Assembly.Address

variable {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {K : ℝ}

def Plan.select {I S : Type} (B : Plan I S) (x : B.source F P K) (U : Set I) :
    B.source F P K := by
  refine ⟨ThinArray.cut U x.val,⟨ThinArray.decay_cut U x.property.1.1,?_⟩,?_⟩
  · rw [ThinArray.cut_inv]
    exact ThinArray.decay_cut U x.property.1.2
  · intro i
    by_cases h : i ∈ U
    · rw [ThinArray.cut_mem _ h]; exact x.property.2 i
    · rw [ThinArray.cut_out _ h]; exact fun _ _ => rfl

variable {S : Type} {I : S → Type} {a : ∀ s, Addresses (I s)}
  {A : All I → ℝ} {L D : S → ℝ} {R : Phases a} {h : Schedule a A L D}

def masked (x : (phase h R).source F P K) (U : Set (All I × ℕ)) :=
  (phase h R).select x (Subtype.val ⁻¹' U)

lemma masked_in (x : (phase h R).source F P K) {U : Set (All I × ℕ)} {i : Nodes R}
    (hi : i.val ∈ U) : (masked x U).val i = x.val i :=
  ThinArray.cut_mem _ (show i ∈ Subtype.val ⁻¹' U from hi)

lemma occupied {x : (phase h R).source F P K} {U : Set (All I × ℕ)} {i : Nodes R}
    (hi : (masked x U).val i ≠ 1) : i.val ∈ U :=
  by_contra (fun hn => hi (ThinArray.cut_out _ (show i ∉ Subtype.val ⁻¹' U from hn)))

def Repeats (x : (phase h R).source F P K) :=
  ∀ i j : Nodes R, i.source = j.source → x.val i = x.val j

theorem partners_next {x : (phase h R).source F P K} (hx : Repeats x)
    {U : Set (All I × ℕ)} (hu : U ⊆ Route.start (Phases.len R))
    {c : ℝ} (hc : ∀ u ∈ U, Phases.delta R u = c) :
    Plan.Partners (masked x U) (masked x (Address.next '' U)) c ∧
      Plan.Partners (masked x (Address.next '' U)) (masked x U) (-c) := by
  constructor
  · intro i hi
    have e := occupied hi
    let j : Nodes R := ⟨Address.next i.val,hu e⟩
    have hj : j.val ∈ Address.next '' U := ⟨i.val,e,rfl⟩
    exact ⟨j,rfl,hc _ e,rfl,by rw [masked_in x e,masked_in x hj,hx i j rfl]⟩
  · intro j hj
    have e := occupied hj
    obtain ⟨u,hu',he⟩ := e
    let i : Nodes R := ⟨u,Nat.le_of_lt (hu hu')⟩
    have h₀ : i.val ∈ U := hu'
    have h₁ : i.source = j.source := by change (Address.next u).1 = j.val.1; rw [he]
    have h₂ : j.val.2 = u.2+1 := congrArg Prod.snd he.symm
    have ed : (phase h R).q j - (phase h R).q i = c := by
      change Phases.pos R j.source j.val.2 - Phases.pos R i.source i.val.2 = c
      rw [← h₁,h₂]
      exact hc u hu'
    exact ⟨i,congrArg Sigma.fst h₁.symm,by linarith,congrArg (gap a) h₁.symm,
      by rw [masked_in x (occupied hj),masked_in x h₀,hx i j h₁]⟩

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ P]

theorem transport_next (hK : 1 ≤ K) {x : (phase h R).source F P K} (hx : Repeats x)
    {U : Set (All I × ℕ)} (hu : U ⊆ Route.start (Phases.len R))
    {c : ℝ} (hc : ∀ u ∈ U, Phases.delta R u = c)
    {o : S} {g : Diff (Space F P)} (hg : Carries K (L o) (D o) c g) :
    g * (phase h R).gather hK (masked x U) o * g⁻¹ =
      (phase h R).gather hK (masked x (Address.next '' U)) o := by
  obtain ⟨e,f⟩ := partners_next hx hu hc
  exact Plan.transport hK e f hg

end HaefligerThurston.Placement
