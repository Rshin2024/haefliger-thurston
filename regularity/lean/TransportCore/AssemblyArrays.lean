import TransportCore.AssemblyPatterns

/-!
# Bounded simultaneous chains and their slot projections

Masks restrict to a subset of slots and extend by identities. They are
idempotent chain maps. They need not be additive in the subset on chains.
In the low-degree product range we need only joint injectivity on homology
of the two projections for each binary split.
-/

namespace FiniteOrderTools.Assembly
noncomputable section

variable {I G V : Type} [AddCommGroup G] [AddCommGroup V]

structure Masks (X : Complex V) (I : Type) where
  cut : Set I → ChainMap X X
  empty : ∀ n, ∀ z ∈ X.chain n, (cut ∅).f z = 0
  full : ∀ n, ∀ z ∈ X.chain n, (cut Set.univ).f z = z
  meet : ∀ S T : Set I, ∀ n, ∀ z ∈ X.chain n, (cut S).f ((cut T).f z) = (cut (S ∩ T)).f z

namespace Masks

variable {X : Complex V} (M : Masks X I) (n : ℕ)

def Detect : Prop := ∀ S : Set I, ∀ z : X.H n,
  (M.cut S).map n z = 0 → (M.cut Sᶜ).map n z = 0 → z = 0

@[simp] lemma empty_map (z : X.H n) : (M.cut ∅).map n z = 0 := by
  obtain ⟨x,rfl⟩ := X.cls_surj n z
  rw [ChainMap.map_cls]
  have e : (M.cut ∅).cyc n x = 0 := Subtype.ext (M.empty n _ x.property.1)
  rw [e,map_zero]

@[simp] lemma full_map (z : X.H n) : (M.cut Set.univ).map n z = z := by
  obtain ⟨x,rfl⟩ := X.cls_surj n z
  rw [ChainMap.map_cls]
  exact congrArg (X.cls n) (Subtype.ext (M.full n _ x.property.1))

lemma meet_map (S T : Set I) (z : X.H n) :
    (M.cut S).map n ((M.cut T).map n z) = (M.cut (S ∩ T)).map n z := by
  obtain ⟨x,rfl⟩ := X.cls_surj n z
  simp only [ChainMap.map_cls]
  exact congrArg (X.cls n) (Subtype.ext (M.meet S T n _ x.property.1))

lemma binary (h : M.Detect n) (S : Set I) (z : X.H n) :
    (M.cut S).map n z + (M.cut Sᶜ).map n z = z := by
  apply sub_eq_zero.mp
  apply h S <;> simp [M.meet_map]

/-- The product formula is used on true homology classes only. -/
lemma split_map (h : M.Detect n) {S T : Set I} (d : Disjoint S T) (z : X.H n) :
    (M.cut (S ∪ T)).map n z = (M.cut S).map n z + (M.cut T).map n z := by
  have eq := M.binary n h S ((M.cut (S ∪ T)).map n z)
  have a : S ∩ (S ∪ T) = S := Set.inter_eq_self_of_subset_left Set.subset_union_left
  have b : Sᶜ ∩ (S ∪ T) = T := by
    ext i
    simp only [Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_union]
    have hd := fun (hs : i ∈ S) (ht : i ∈ T) => Set.disjoint_left.mp d hs ht
    tauto
  rw [M.meet_map,M.meet_map,a,b] at eq
  exact eq.symm

end Masks

def coord (d : I → G →+ G) : (I → G) →+ (I → G) where
  toFun x i := d i (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def clip (S : Set I) : (I → G) →+ (I → G) := by
  classical
  exact ⟨⟨fun z i => if i ∈ S then z i else 0, by ext i; simp⟩, by
    intro x y
    ext i
    by_cases h : i ∈ S <;> simp [h]⟩

lemma clip_apply (S : Set I) (x : I → G) (i : I) [Decidable (i ∈ S)] :
    clip S x i = if i ∈ S then x i else 0 := by
  classical
  simp [clip]

lemma clip_union {S T : Set I} (h : Disjoint S T) (x : I → G) :
    clip (S ∪ T) x = clip S x + clip T x := by
  classical
  funext i
  by_cases hs : i ∈ S
  · have ht := Set.disjoint_left.mp h hs
    simp [clip_apply,hs,ht]
  · simp [clip_apply,hs]

/-- A degreewise section to unnormalized free chains. Only detection
of zero in the two directions shown here is needed. -/

structure Slots (I G V : Type) [AddCommGroup G] [AddCommGroup V] where
  X : Complex V
  bottom : ∀ z ∈ X.chain 0, X.d z = 0
  mask : Masks X I
  d : I → G →+ G
  eval : V →+ (I → G)
  diff : ∀ n, ∀ z ∈ X.chain n, coord d (eval z) = eval (X.d z)
  restrict : ∀ S : Set I, ∀ n, ∀ z ∈ X.chain n, eval ((mask.cut S).f z) = clip S (eval z)
  raw : ∀ n, ∀ z ∈ X.chain n,
    ∃ U : Type, ∃ b : U, ∃ u : FreeAbelianGroup (I → U),
      (∀ i, eval z i = 0 → Patterns.read i u = 0) ∧
      (∀ S : Set I, S.Nonempty →
        FreeAbelianGroup.map (Patterns.rawCut b S) u = 0 → (mask.cut S).f z = 0)

namespace Slots

variable (L : Slots I G V) (n : ℕ)

def Q : Complex (I → G) where
  chain n := (L.X.chain n).map L.eval
  d := coord L.d
  down n := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,L.X.down n _ hx,(L.diff _ _ hx).symm⟩
  sq n := by
    rintro _ ⟨x,hx,rfl⟩
    rw [L.diff _ _ hx,L.diff _ _ (L.X.down n _ hx),L.X.sq n _ hx,map_zero]

def project : ChainMap L.X L.Q where
  f := L.eval
  grade _ z hz := ⟨z,hz,rfl⟩
  commute := L.diff

lemma masked {x : I → G} (hx : x ∈ L.Q.chain n) (S : Set I) :
    clip S x ∈ L.Q.chain n := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨_,(L.mask.cut S).grade n _ hz,L.restrict S n _ hz⟩

lemma split_zero {z : V} (hz : z ∈ L.X.chain n) (e : L.eval z = 0) :
    Split (fun S : Set I => (L.mask.cut S).f z = 0) := by
  obtain ⟨U,b,u,h,r⟩ := L.raw n _ hz
  apply (Patterns.cancel b u (fun i => h i (congrFun e i))).weaken
  intro S hs
  rcases S.eq_empty_or_nonempty with p|p
  · rw [p,L.mask.empty _ _ hz]
  · exact r S p (hs p)

/-- A cycle after projection admits an honest simultaneous cycle with
that exact projection. The discrepancy is removed by finite splitting. -/
theorem lift_cycle {x : I → G} (hx : x ∈ L.Q.cycles n) :
    ∃ z ∈ L.X.cycles n, L.eval z = x := by
  obtain ⟨⟨y,hy,rfl⟩,e⟩ := (L.Q.cycle n).mp hx
  have zero : L.eval (L.X.d y) = 0 := (L.diff n _ hy).symm.trans e
  cases n with
  | zero => exact ⟨y,⟨hy,L.bottom _ hy⟩,rfl⟩
  | succ n =>
    let P (S : Set I) := ∃ z ∈ L.X.cycles (n+1), L.eval z = clip S (L.eval y)
    have parts : Split P := by
      apply (L.split_zero n (L.X.down n _ hy) zero).weaken
      intro S h
      refine ⟨_,(L.X.cycle _).mpr ⟨(L.mask.cut S).grade _ _ hy,?_⟩,L.restrict S _ _ hy⟩
      rw [(L.mask.cut S).commute _ _ hy,h]
    have emp : P ∅ := by
      refine ⟨0,AddSubgroup.zero_mem _,?_⟩
      ext i
      simp [clip_apply]
    have union (S T : Set I) (hd : Disjoint S T) (hs : P S) (ht : P T) : P (S ∪ T) := by
      obtain ⟨u,hu,eu⟩ := hs
      obtain ⟨v,hv,ev⟩ := ht
      exact ⟨_,AddSubgroup.add_mem _ hu hv,by rw [map_add,eu,ev,clip_union hd]⟩
    obtain ⟨z,hz,ez⟩ := parts.collect emp union
    exact ⟨z,hz,by rw [ez]; ext i; simp [clip_apply]⟩

theorem project_surjective : Function.Surjective (L.project.map n) := by
  apply (L.project.map_surjective_iff n).mpr
  intro x hx
  obtain ⟨z,hz,e⟩ := L.lift_cycle n hx
  exact ⟨z,hz,by rw [show L.project.f z = x from e, sub_self]; exact AddSubgroup.zero_mem _⟩

/-- No product formula is needed to fill a lower-degree cycle. -/
theorem lower (h : Subsingleton (L.X.H n)) : Subsingleton (L.Q.H n) := by
  apply (L.Q.vanishes n).mpr
  intro x hx
  obtain ⟨z,hz,rfl⟩ := L.lift_cycle n hx
  exact L.project.onBounds n ((L.X.vanishes n).mp h hz)

lemma zero_cls (h : L.mask.Detect n) (z : L.X.cycles n) (e : L.eval z = 0) :
    L.X.cls n z = 0 := by
  let P (S : Set I) := (L.mask.cut S).map n (L.X.cls n z) = 0
  have r : Split P := by
    apply (L.split_zero n z.property.1 e).weaken
    intro S hs
    have k : (L.mask.cut S).cyc n z = 0 := Subtype.ext hs
    unfold P
    rw [ChainMap.map_cls,k,map_zero]
  have k := r.collect (L.mask.empty_map n _) (by
    intro S T hd a b
    unfold P at *
    rw [L.mask.split_map n h hd,a,b,add_zero])
  exact (L.mask.full_map n _).symm.trans k

theorem project_injective (h : L.mask.Detect n) : Function.Injective (L.project.map n) := by
  apply (L.project.map_injective_iff n).mpr
  intro z hz hb
  obtain ⟨_,⟨v,hv,rfl⟩,e⟩ := hb
  have a : L.X.d v ∈ L.X.bounds n := ⟨v,hv,rfl⟩
  have b := (L.X.cycles n).sub_mem hz (L.X.bounds_le n a)
  have k : L.eval (z - L.X.d v) = 0 := by
    rw [map_sub,← L.diff _ _ hv,show coord L.d (L.eval v) = L.eval z from e,sub_self]
  have c := (L.X.cls_zero n ⟨_,b⟩).mp (L.zero_cls n h ⟨_,b⟩ k)
  have q : z - L.X.d v + L.X.d v ∈ L.X.bounds n := AddSubgroup.add_mem _ c a
  rwa [sub_add_cancel] at q

def comparison (h : L.mask.Detect n) : L.X.H n ≃+ L.Q.H n :=
  AddEquiv.ofBijective _ ⟨L.project_injective n h,L.project_surjective n⟩

lemma comparison_cls (h : L.mask.Detect n) (z : L.X.cycles n) :
    L.comparison n h (L.X.cls n z) = L.Q.cls n (L.project.cyc n z) := rfl

end Slots

end
end FiniteOrderTools.Assembly
