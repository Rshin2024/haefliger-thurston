import HigherRealTorusApprox
import PairedRight

/-! A normalized shuffle with an old coefficient list acts on one
entry or on a pair by a common choice of paths. -/

noncomputable section
namespace HaefligerThurston.Prelim
open Refinement Refinement.Tuples

variable {G : Type} [Group G] {n m k : ℕ}
  {U V : Set G} {R T : Set (G × G)} {x y : Normal G}

def sends (u : List G) (U V : Set G) :=
  ∀ a ∈ u, ∀ b ∈ u, ∀ g ∈ U, a*g*b⁻¹ ∈ V

def sendsPair (u : List G) (R T : Set (G × G)) :=
  ∀ a ∈ u, ∀ b ∈ u, ∀ t ∈ R, (a*t.1*b⁻¹,a*t.2*b⁻¹) ∈ T

lemma Ratios.map {X Y : Type} [Group Y] {v : List X} {U : Set Y}
    (f : X → Y) (h : ∀ x ∈ v, ∀ y ∈ v, f x * (f y)⁻¹ ∈ U) :
    Ratios U (v.map f) := by
  intro u hu w hw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
  exact h _ ha _ hb

lemma mix_hall {u : List G} (e : u.length = m+1) (h : sends u U V)
    (hy : Hall U n y) : Terms (Hall V (m+n)) (2^(m+n)) (simplex u * y) := by
  obtain ⟨v,l,hv,rfl⟩ := hy
  let S := {x | x ∈ u}
  let W := {x | x ∈ v}
  have hp := pair_count (S:=S) (T:=W) u v m n e l (fun _ h => h) (fun _ h => h)
  apply (hp.enlarge (Nat.choose_le_two_pow _ _)).change (induced (fun p : G × G => p.1*p.2))
  rintro _ ⟨w,hw,he,rfl⟩
  rw [induced_simplex]
  refine ⟨_,by rw [List.length_map,hw],Ratios.map _ ?_,rfl⟩
  intro a ha b hb
  simp only [mul_inv_rev,← mul_assoc]
  have t := h _ (he a ha).1 _ (he b hb).1 _ (hv _ (he a ha).2 _ (he b hb).2)
  rwa [← mul_assoc] at t

def both (p : G × (G × G)) := (p.1 * p.2.1,p.1 * p.2.2)

lemma mix_twin_identity (a : Normal G) (b : Normal (G × G)) :
    a * twinMap G b = twinMap G (induced both (pair a b)) := by
  rw [twinMap,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,mul_sub,
    induced_comp,induced_comp]
  have he (f : G × G → G) :
      a * induced f b = induced (fun p : G × (G × G) => p.1 * f p.2) (pair a b) := by
    have t := pair_natural id f a b
    rw [induced_id] at t
    change induced (fun p : G × G => p.1 * p.2) (pair a (induced f b)) = _
    rw [t,induced_comp];rfl
  rw [he,he];rfl

lemma mix_twin {u : List G} (e : u.length = m+1) (h : sendsPair u R T)
    (hy : Twin R n y) : Terms (Twin T (m+n)) (2^(m+n)) (simplex u * y) := by
  obtain ⟨v,l,hv,rfl⟩ := hy
  let S := {x | x ∈ u}
  let W := {x | x ∈ v}
  have hp := pair_count (S:=S) (T:=W) u v m n e l (fun _ h => h) (fun _ h => h)
  rw [mix_twin_identity]
  apply (hp.enlarge (Nat.choose_le_two_pow _ _)).change ((twinMap G).comp (induced both))
  rintro _ ⟨w,hw,he,rfl⟩
  rw [AddMonoidHom.comp_apply,induced_simplex]
  refine ⟨_,by rw [List.length_map,hw],Ratios.map _ ?_,rfl⟩
  intro a ha b hb
  have t := h _ (he a ha).1 _ (he b hb).1 _ (hv _ (he a ha).2 _ (he b hb).2)
  simpa only [both,Prod.mul_def,Prod.fst_inv,Prod.snd_inv,mul_inv_rev,← mul_assoc] using t

lemma Hall.weaken (h : Hall U n y) (e : U ⊆ V) : Hall V n y := by
  obtain ⟨v,hv,he,rfl⟩ := h
  exact ⟨v,hv,fun a u b w => e (he a u b w),rfl⟩

lemma Twin.weaken (h : Twin R n y) (e : R ⊆ T) : Twin T n y := by
  obtain ⟨v,hv,he,rfl⟩ := h
  exact ⟨v,hv,fun a u b w => e (he a u b w),rfl⟩

end HaefligerThurston.Prelim
