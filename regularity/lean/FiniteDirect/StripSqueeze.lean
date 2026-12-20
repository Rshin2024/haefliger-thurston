import FiniteDirect.StripConstant
import FiniteDirect.StripPrism

/-!
# Contraction by squeezing one free end

Only the finite support of the cycle has to be sent to the constant
simplex. The choice of the homotopy may depend on that finite set.
-/
noncomputable section
namespace FiniteOrderTools.Strip

variable {X Y : Obj} {p N : ℕ}

namespace Movie

lemma send_eq (H : Movie X Y) (b : Bool) (g : Map X Y) (z : X.Ch p)
    (e : ∀ x ∈ z.support, H.endpoint b x = g.app x) :
    H.send b p z = g.push p z := by
  apply Obj.on_support _ _ z
  intro x hx
  rw [send_gen,e x hx,Map.push_gen]

lemma to_map (f : Map (X.prod (Obj.tuples Bool)) X) (g : Map X X)
    (z : X.Ch (p+1)) (hz : X.d p z = 0)
    (e : ∀ x ∈ z.support, f.app (x,fun _ => false) = x ∧
      f.app (x,fun _ => true) = g.app x) :
    ∃ w : X.Ch (p+2), X.d (p+1) w = g.push (p+1) z - z := by
  obtain ⟨w,hw⟩ := (ofMap f).cycle z (fun _ _ => trivial) hz
  have a := (ofMap f).send_eq false (Map.ident X) z
    (fun x hx => (endpoint_ofMap f x false).trans (e x hx).1)
  have b := (ofMap f).send_eq true g z
    (fun x hx => (endpoint_ofMap f x true).trans (e x hx).2)
  have u : (Map.ident X).push (p+1) z = z := by
    have v := Obj.on_support ((Map.ident X).push (p+1)) LinearMap.id z
    simp only [Map.push_gen,LinearMap.id_apply] at v
    exact v fun x _ => rfl
  exact ⟨w,by rw [hw,a,b,u]⟩

end Movie

theorem Acyclic.squeeze (b : X.simplex 0)
    (h : ∀ p, p+1 ≤ N → ∀ s : Finset (X.simplex (p+1)),
      ∃ f : Map (X.prod (Obj.tuples Bool)) X, ∀ x ∈ s,
        f.app (x,fun _ => false) = x ∧ f.app (x,fun _ => true) = X.base b (p+1)) :
    Acyclic X N := by
  intro p hp z hz
  obtain ⟨f,hf⟩ := h p hp z.support
  obtain ⟨u,hu⟩ := Movie.to_map f (Map.constant X b) z hz hf
  obtain ⟨v,hv⟩ := Map.constant_cycle b hz
  exact ⟨v-u,by rw [map_sub,hv,hu,sub_sub_cancel]⟩

theorem Acyclic.of_homotopy (h : Acyclic Y N) (a : Map X Y) (b : Map Y X)
    (f : Map (X.prod (Obj.tuples Bool)) X)
    (e : ∀ k (x : X.simplex k), f.app (x,fun _ => false) = x ∧
      f.app (x,fun _ => true) = b.app (a.app x)) :
    Acyclic X N := by
  intro p hp z hz
  obtain ⟨w,hw⟩ := h p hp (a.push _ z) (by rw [Map.d_push,hz,map_zero])
  obtain ⟨u,hu⟩ := Movie.to_map f (b.comp a) z hz (fun x _ => e _ x)
  exact ⟨b.push _ w-u,by rw [map_sub,Map.d_push,hw,hu,Map.push_comp,sub_sub_cancel]⟩

end FiniteOrderTools.Strip
