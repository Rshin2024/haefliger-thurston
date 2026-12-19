import HigherRealTorusScale

/-! Simultaneous testing of every signed occurrence of a finite deck. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Filter IntegralBar Prelim Homogeneous

variable {A E G : Type} [Group G] {L : Filter E}

lemma checked_list {f : E → A → Prop} (u : List A)
    (h : ∀ a, ∀ᶠ x in L, f x a) :
    ∀ᶠ x in L, ∀ a ∈ u, f x a := by
  induction u with
  | nil => simp
  | cons a u ih =>
    filter_upwards [h a,ih] with x he ht
    exact List.forall_mem_cons.mpr ⟨he,ht⟩

theorem collect {D : Tower} {p n : ℕ} (P : D.Filled p)
    (f : E → Read D G (n+1)) (g : E → Read D G n)
    (U V : E → Set G) (R T : E → Set (G × G))
    (scope : ∀ a : Homogeneous.Vec (D.G (n+1) (n+1)) (n+2), ∀ᶠ e in L,
      ∀ x, (∀ i, x i ∈ U e) → Small (V e) (f e x ∘ a))
    (start : ∀ᶠ e in L, ∀ x, (∀ i, x i ∈ U e) →
      Close (T e) x (f e x ∘ original D (n+1)))
    (prod : ∀ a : Homogeneous.Vec (D.G (n+1) (n+1)) (n+2), ∀ j, ∀ᶠ e in L,
      ∀ x, (∀ i, x i ∈ U e) → Close (T e) (f e x ∘ mergeAt j a) (mergeAt j (f e x ∘ a)))
    (earlier : ∀ a : Homogeneous.Vec (D.G n n) (n+1), ∀ s : Option (Fin (n+1)), ∀ᶠ e in L,
      ∀ x, (∀ i, x i ∈ U e) → Close (T e) ((f e x ∘ named D s) ∘ a) (g e (Prelim.face s x) ∘ a))
    (pair : ∀ a : Homogeneous.Vec (D.G n n) (n+1), ∀ᶠ e in L,
      ∀ x y, (∀ i, (x i,y i) ∈ R e) → Close (T e) (g e x ∘ a) (g e y ∘ a)) :
    ∀ᶠ e in L, Tests P (f e) (g e) (U e) (V e) (R e) (T e) := by
  filter_upwards [checked_list (P.lists (n+1)) (fun a => scope a.2),start,
    checked_list (P.lists (n+1)) (fun a => eventually_all.mpr (prod a.2)),
    checked_list (P.lists n) (fun a => eventually_all.mpr (earlier a.2)),
    checked_list (P.lists n) (fun a => pair a.2)] with e hv hs hp he ht
  exact ⟨fun x hx a ha => hv a ha x hx,hs,fun x hx a ha j => hp a ha j x hx,
    fun x hx s a ha => he a ha s x hx,fun x y hxy a ha => ht a ha x y hxy⟩

end HaefligerThurston.TorusCalc
