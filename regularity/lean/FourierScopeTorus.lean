import FourierScopeWidth
/-!
# Common translation symmetry as an unrestricted subgroup test
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Scope
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative

variable {G I J : Type} [Group G] {D k l₀ n m p r v : ℕ}
  {s t i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I G} {y : Col J G} {w : Col (I × J) G} {a b : G}
  {S : Tags I} {V : Tags J} {τ : I → Bool} {η : J → Bool}
  {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
  {B : Subgroup G} {P : Wall.Price} {F : I → Prop}

open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Center
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {s : Schedule ι H n} {L : Set (Space ι)}

omit [DecidableEq ι] in
lemma commute_inv {g : Lifts ι} (h : commutes L (action g)) :
    commutes L (action g⁻¹) := by
  intro v hv x
  have e : action g (action g⁻¹ x) = x := by simpa using action_inv g⁻¹ x
  have q := h v hv (action g⁻¹ x)
  rw [e] at q
  rw [←q,action_inv]

def group (L : Set (Space ι)) : Subgroup (Actual ι) where
  carrier := WSym (torus ι) L
  one_mem' := ⟨1,map_one _,fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl,h⟩ ⟨g,rfl,v⟩
    exact ⟨f*g,map_mul _ _ _,commute_mul h v⟩
  inv_mem' := by
    rintro _ ⟨f,rfl,h⟩
    exact ⟨f⁻¹,map_inv _ _,commute_inv h⟩

def clean (H : Radius) (n : ℕ) (L : Set (Space ι))
    (x : (formalResolution ι H n).index) := Supports L ((formalResolution ι H n).assigned x)

def family (H : Radius) (n : ℕ) (L : Set (Space ι)) : Tags (formalResolution ι H n).index where
  ok _ := clean H n L
  mono _ u := u

lemma accept (s : Schedule ι H n) (P : Wall.Price) (i : ℕ)
    (ho : ¬ s.Live 0)
    {x : (formalResolution ι H n).index →₀ Normal (Actual ι)}
    (u : (scale (group s.sym) P).centered (family H n s.sym)
      (formalResolution ι H n).height i m x) (e : m≤p) :
    s.RawItem (torus ι) Set.univ (Mix.Y s p) p m x := by
  obtain ⟨j,_,q,hj,⟨W,g,w,hw,hv,rfl⟩,d,rfl⟩ := u
  have he : W ⊆ WSym (torus ι) s.sym := fun _ h => (g.actor h).1
  have h := witness_off s (torus ι) ho he p
  have hp : q≤2^p := (by omega : q≤p).trans Nat.lt_two_pow_self.le
  exact ⟨single_degree _ _ d (simplex_grade hw),j,w,(labels_all s ho p (p+1) j).mpr
    ⟨by omega,hj⟩,by omega,by omega,fun _ _ => trivial,
    fun a ha b hb => h a (hv _ ha) b (hv _ hb),rfl⟩

lemma send (s : Schedule ι H n) (P : Wall.Price) (i : ℕ)
    {x : (formalResolution ι H n).index →₀ Normal (Actual ι)}
    (u : Terms (Cluster.items (poly D) (s.actualWords (torus ι) Set.univ)
      (Mix.Y s p) k m) r x) :
    Terms ((scale (group s.sym) P).centered (family H n s.sym)
      (formalResolution ι H n).height i m) r x := by
  apply Mix.replace u
  rintro _ ⟨⟨j,_,b,⟨W,t,hg,_,w,hw,hv,rfl⟩,rfl⟩,d⟩
  have h : W ⊆ WSym (torus ι) s.sym := witness_sym s _ hg.1
  have a : clean H n s.sym j := (((formalResolution ι H n).active s (p+1) k j).mp b).2
  exact Mix.slot a (good _ _ _ _ (fun _ hx => h (hv _ hx))) (by omega) d

end HaefligerThurston.Fourier.Tower.Scope
