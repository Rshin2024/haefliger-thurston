import HopfCost

/-!
# Literal transitions by finite-alphabet summation rules

Unused symbols are sent to the identity. The original list shape is
retained and the transition agrees with the padded slot operation
`Summation.instantiate` at every natural index.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Rewrite
open Summation
open scoped Classical commutatorElement

variable {G X : Type} [Group G] {A : G → Prop} {u v : Word G} {r : Rule}

def Uses (r : Rule) (A : G → Prop) (u v : Word G) : Prop :=
  ∃ z : r.Alphabet → G, (∀ x, A (z x)) ∧
    onWord (FreeGroup.lift z) r.before = u ∧ onWord (FreeGroup.lift z) r.after = v

lemma Uses.slots (h : Uses r A u v) :
    ∃ z : r.Alphabet → G, (∀ x, A (z x)) ∧
      (∀ k, entry u k = instantiate r.before z k) ∧
      (∀ k, entry v k = instantiate r.after z k) := by
  obtain ⟨z,hz,rfl,rfl⟩ := h
  exact ⟨z,hz,entry_onWord _ _,entry_onWord _ _⟩

lemma Uses.equal (h : Uses r A u v) : val u = val v := by
  obtain ⟨z,_,rfl,rfl⟩ := h
  rw [val_map,val_map,r.law]

lemma Uses.lengths (h : Uses r A u v) : u.length = r.before.length ∧ v.length = r.after.length := by
  obtain ⟨_,_,rfl,rfl⟩ := h
  exact ⟨on_length _ _,on_length _ _⟩

lemma Uses.weaken {B : G → Prop} (h : Uses r A u v) (e : ∀ x, A x → B x) :
    Uses r B u v := by
  obtain ⟨z,hz,h,k⟩ := h
  exact ⟨z,fun i => e _ (hz i),h,k⟩

/-- In an arbitrary central extension all commutator lifts agree. -/
lemma Uses.lifted {E : Type} [Group E] (h : Uses r A u v) (C : Central E G) :
    val (C.up u) = val (C.up v) := by
  obtain ⟨z,_,rfl,rfl⟩ := h
  let f : FreeGroup r.Alphabet →* E := FreeGroup.lift (C.lift ∘ z)
  have e : C.p.comp f = FreeGroup.lift z := by
    apply FreeGroup.ext_hom
    intro x
    simp [f]
  have t (l : Word (FreeGroup r.Alphabet)) :
      val (C.up (onWord (FreeGroup.lift z) l)) = f (val l) := by
    induction l with
    | nil => rw [val,map_one]; rfl
    | cons p l ih =>
      change ⁅C.lift (FreeGroup.lift z p.1),C.lift (FreeGroup.lift z p.2)⁆ *
        val (C.up (onWord (FreeGroup.lift z) l)) = f (⁅p.1,p.2⁆ * val l)
      rw [map_mul,map_commutatorElement,ih]
      congr 1
      exact C.same ((C.p_lift _).trans (DFunLike.congr_fun e _).symm)
        ((C.p_lift _).trans (DFunLike.congr_fun e _).symm)
  rw [t,t,r.law]

def index (S : Finset X) (x : X) : Option (↥S) :=
  if h : x ∈ S then some ⟨x,h⟩ else none

def restrictVars (S : Finset X) (z : X → G) : Option (↥S) → G
  | none => 1
  | some x => z x.val

def finiteRule (r : Rule) (S : Finset r.Alphabet) : Rule where
  Alphabet := Option (↥S)
  before := onWord (FreeGroup.map (index S)) r.before
  after := onWord (FreeGroup.map (index S)) r.after
  law := by rw [val_map,val_map,r.law]

lemma limited (r : Rule) (S : Finset r.Alphabet) : Finite (finiteRule r S).Alphabet :=
  inferInstanceAs (Finite (Option (↥S)))

lemma width_finite (r : Rule) (S : Finset r.Alphabet) : (finiteRule r S).width = r.width := by
  rw [Rule.width,Rule.width]
  exact congrArg₂ max (on_length _ _) (on_length _ _)

lemma eval_restrict {S : Finset X} {K : ℕ} {l : Word (FreeGroup X)} (h : Supported S K l)
    (z : X → G) :
    onWord (FreeGroup.lift (restrictVars S z)) (onWord (FreeGroup.map (index S)) l) =
      onWord (FreeGroup.lift z) l := by
  rw [on_comp]
  have e : (FreeGroup.lift (restrictVars S z)) ∘ FreeGroup.map (index S) =
      FreeGroup.lift (restrictVars S z ∘ index S) :=
    funext (eval_map _ _)
  rw [e]
  apply h.congr
  intro x hx
  simp [index,hx,restrictVars]

lemma use_finite {S : Finset r.Alphabet} {K : ℕ}
    (a : Supported S K r.before) (b : Supported S K r.after)
    (z : r.Alphabet → G) (h1 : A 1) (hz : ∀ x ∈ S, A (z x))
    (old : onWord (FreeGroup.lift z) r.before = u)
    (new : onWord (FreeGroup.lift z) r.after = v) :
    Uses (finiteRule r S) A u v := by
  refine ⟨restrictVars S z,?_,(eval_restrict a z).trans old,(eval_restrict b z).trans new⟩
  rintro (_|x)
  · exact h1
  · exact hz _ x.property

end HaefligerThurston.Hopf.Rewrite
