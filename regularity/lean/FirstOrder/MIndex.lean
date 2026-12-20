import FirstOrder.Model
import TransportCore.PlaceComplexMap
import Mathlib.Data.Set.Finite.Lattice

/-! # Finite-fiber maps and extension by identity on order-one arrays -/
noncomputable section
namespace HTFirst
open FiniteOrderTools.Placement.Linear
open Filter

def Lower (n p : ℕ) : Prop :=
  ∀ (I : Type) [Countable I] (j : ℕ), j < p → Subsingleton ((X n I).complex.H j)

variable {n k : ℕ} {I J D T : Type}

theorem decays_copySome (x : Arr n I k) (u : J → Option I)
    (h : ∀ i, (u ⁻¹' {some i}).Finite) :
    Decays (fun j => (u j).elim (idle n k) x.val) := by
  intro ε hε
  have bad : {i | ¬ Bound (x.val i) ε}.Finite := x.property ε hε
  have pre : (u ⁻¹' (some '' {i | ¬ Bound (x.val i) ε})).Finite := by
    apply (bad.image some).preimage'
    rintro _ ⟨i,_,rfl⟩
    exact h i
  change {j | ¬ Bound ((u j).elim (idle n k) x.val) ε}.Finite
  refine pre.subset ?_
  intro j hj
  change ¬ Bound ((u j).elim (idle n k) x.val) ε at hj
  change u j ∈ some '' _
  cases e : u j with
  | none => rw [e] at hj; exact (hj (idle_bound n k hε.le)).elim
  | some i => rw [e] at hj; exact ⟨i,hj,rfl⟩

def copySome (n : ℕ) (u : J → Option I) (h : ∀ i, (u ⁻¹' {some i}).Finite) :
    Model.Map (X n I) (X n J) where
  f {k} x := ⟨fun j => (u j).elim (idle n k) x.val,decays_copySome x u h⟩
  based k := by
    apply Subtype.ext
    funext j
    change (u j).elim (idle n k) (fun _ => idle n k) = idle n k
    cases u j <;> rfl
  pull {k m} x v := by
    apply Subtype.ext
    funext j
    change (u j).elim (idle n m) (pull v x).val =
      FiniteTransport.take v ((u j).elim (idle n k) x.val)
    cases u j <;> rfl

def copy (n : ℕ) (u : J → I) (h : ∀ i, (u ⁻¹' {i}).Finite) :
    Model.Map (X n I) (X n J) :=
  copySome n (some ∘ u) (fun i => by simpa [Set.preimage,Function.comp] using h i)

theorem copy_apply (u : J → I) (h : ∀ i, (u ⁻¹' {i}).Finite) (x : Arr n I k) (j : J) :
    ((copy n u h).f x).val j = x.val (u j) := rfl

def restrict (n : ℕ) (f : J ↪ I) : Model.Map (X n I) (X n J) :=
  copy n f (fun _ => (Set.finite_singleton _).preimage_embedding _)

def read (n : ℕ) (I : Type) (t : T) : Model.Map (X n (I × T)) (X n I) :=
  restrict n ⟨fun i => (i,t),fun _ _ h => (Prod.mk.inj h).1⟩

theorem read_apply (t : T) (x : Arr n (I × T) k) (i : I) :
    ((read n I t).f x).val i = x.val (i,t) := rfl


private def backIndex (f : I ↪ J) : J → Option I :=
  Function.extend f some (fun _ => none)

private theorem back_index (f : I ↪ J) (i : I) : backIndex f (f i) = some i :=
  f.injective.extend_apply _ _ _

private theorem back_out (f : I ↪ J) {j : J} (h : j ∉ Set.range f) : backIndex f j = none :=
  Function.extend_apply' _ _ _ h

private theorem back_finite (f : I ↪ J) (i : I) :
    (backIndex f ⁻¹' {some i}).Finite := by
  apply (Set.finite_singleton (f i)).subset
  intro j hj
  change backIndex f j = some i at hj
  by_cases h : j ∈ Set.range f
  · obtain ⟨a,rfl⟩ := h
    rw [back_index] at hj
    exact congrArg f (Option.some.inj hj)
  · rw [back_out f h] at hj
    contradiction

def push (n : ℕ) (f : I ↪ J) : Model.Map (X n I) (X n J) :=
  copySome n (backIndex f) (back_finite f)

def put (n : ℕ) (I : Type) (f : D ↪ T) :
    Model.Map (X n (I × D)) (X n (I × T)) :=
  push n ((Function.Embedding.refl I).prodMap f)

def root (n : ℕ) (I : Type) (t : T) : Model.Map (X n I) (X n (I × T)) :=
  push n ⟨fun i => (i,t),fun _ _ h => (Prod.mk.inj h).1⟩


theorem push_apply (f : I ↪ J) (x : Arr n I k) (i : I) :
    ((push n f).f x).val (f i) = x.val i := by
  change (backIndex f (f i)).elim (idle n k) x.val = _
  rw [back_index]
  rfl

theorem push_out (f : I ↪ J) (x : Arr n I k) (j : J) (h : j ∉ Set.range f) :
    ((push n f).f x).val j = idle n k := by
  change (backIndex f j).elim (idle n k) x.val = _
  rw [back_out f h]
  rfl

theorem put_apply (f : D ↪ T) (x : Arr n (I × D) k) (i : I) (a : D) :
    ((put n I f).f x).val (i,f a) = x.val (i,a) :=
  push_apply ((Function.Embedding.refl I).prodMap f) x (i,a)

theorem put_out (f : D ↪ T) (x : Arr n (I × D) k) (i : I) (t : T)
    (h : t ∉ Set.range f) : ((put n I f).f x).val (i,t) = idle n k := by
  apply push_out ((Function.Embedding.refl I).prodMap f)
  rintro ⟨⟨j,a⟩,e⟩
  exact h ⟨a,congrArg Prod.snd e⟩

theorem root_apply (t : T) (x : Arr n I k) (i : I) :
    ((root n I t).f x).val (i,t) = x.val i :=
  push_apply ⟨fun j => (j,t),fun _ _ e => (Prod.mk.inj e).1⟩ x i

theorem root_out (t : T) (x : Arr n I k) (i : I) (u : T) (h : u ≠ t) :
    ((root n I t).f x).val (i,u) = idle n k := by
  unfold root
  apply push_out
  rintro ⟨j,e⟩
  exact h (congrArg Prod.snd e.symm)


def double (n : ℕ) (J : Type) : Model.Map (X n J) (X n (J × Bool)) :=
  copy n Prod.fst (fun j => by
    apply (Set.finite_range (fun b : Bool => (j,b))).subset
    rintro ⟨a,b⟩ (h : a = j)
    exact ⟨b,Prod.ext h.symm rfl⟩)

def branch (n : ℕ) (J : Type) (b : Bool) : Model.Map (X n J) (X n (J × Bool)) :=
  root n J b

theorem double_apply (x : Arr n J k) (j : J) (b : Bool) :
    ((double n J).f x).val (j,b) = x.val j := rfl

theorem branch_apply (b : Bool) (x : Arr n J k) (j : J) :
    ((branch n J b).f x).val (j,b) = x.val j := root_apply _ _ _

theorem branch_out (b : Bool) (x : Arr n J k) (j : J) (c : Bool) (h : c ≠ b) :
    ((branch n J b).f x).val (j,c) = idle n k := root_out _ _ _ _ h

def twin (n : ℕ) (I D : Type) : Model.Map (X n (I × D)) (X n (I × (D × Bool))) :=
  copy n (fun j => (j.1,j.2.1)) (fun v => by
    apply (Set.finite_range (fun b : Bool => (v.1,(v.2,b)))).subset
    rintro ⟨i,a,b⟩ (h : (i,a) = v)
    subst v
    exact ⟨b,rfl⟩)

def twin_branch (n : ℕ) (I D : Type) (b : Bool) :
    Model.Map (X n (I × D)) (X n (I × (D × Bool))) :=
  put n I ⟨fun a => (a,b),fun _ _ e => (Prod.mk.inj e).1⟩

theorem twin_apply (x : Arr n (I × D) k) (i : I) (a : D) (b : Bool) :
    ((twin n I D).f x).val (i,a,b) = x.val (i,a) := rfl

theorem twin_branch_apply (b : Bool) (x : Arr n (I × D) k) (i : I) (a : D) :
    ((twin_branch n I D b).f x).val (i,a,b) = x.val (i,a) :=
  put_apply ⟨fun j => (j,b),fun _ _ e => (Prod.mk.inj e).1⟩ x i a

theorem twin_branch_out (b : Bool) (x : Arr n (I × D) k) (i : I) (a : D) (c : Bool)
    (h : c ≠ b) : ((twin_branch n I D b).f x).val (i,a,c) = idle n k := by
  unfold twin_branch
  apply put_out
  rintro ⟨j,e⟩
  exact h (congrArg Prod.snd e.symm)

end HTFirst
