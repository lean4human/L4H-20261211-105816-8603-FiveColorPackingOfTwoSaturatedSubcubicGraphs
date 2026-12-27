import Structure
import Brooks
import Marking

/-!
Vertices of the first region outside the marks use colours 1, 2, 3.
A pair of marks joined through a low vertex both use 0 and their common
neighbour uses 4. Unpaired marks use 4 and all other low vertices use 0.
-/
namespace Four
namespace Initial
open Finset
variable {V : Type} {R : V → V → Prop} {H S M B : Finset V} {x y z : V}

lemma reverse (p : Phase R H S M) (e : Near R x y) : Near R y x := by
  refine ⟨e.1.symm,?_⟩
  rcases e.2 with xy | ⟨v,xv,yv⟩
  · exact .inl (p.core.symm xy)
  · exact .inr ⟨v,yv,xv⟩

lemma low_end (p : Phase R H S M) (hx : x ∉ H) (xy : R x y) : y ∈ H := by
  obtain ⟨a,ha,b,hb,_,edge⟩ := p.core.low x hx
  rcases (edge _).mp xy with rfl | rfl
  · exact ha
  · exact hb

/-- Every marked vertex has a unique low neighbour. -/
lemma low_unique (p : Phase R H S M) (hx : x ∈ M) (hy : y ∉ H) (hz : z ∉ H)
    (xy : R x y) (xz : R x z) : y = z := by
  classical
  obtain ⟨a,ha,b,hb,ab,xa,xb⟩ := p.mark.internal _ hx
  obtain ⟨u,v,w,_,_,_,edge⟩ := p.core.high _ (p.sub (p.mark.sub hx))
  have sc : ({u,v,w} : Finset V).card ≤ 3 := by
    have := card_insert_le u {v,w}
    have := card_insert_le v {w}
    rw [card_singleton] at this
    omega
  have adj (t) (e : R x t) : t ∈ ({u,v,w} : Finset V) := by
    simpa using (edge t).mp e
  have yne : y ∉ ({a,b} : Finset V) := by
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact hy (p.sub ha)
    · exact hy (p.sub hb)
  by_contra yz
  have zne : z ∉ ({y,a,b} : Finset V) := by
    simp only [mem_insert,mem_singleton]
    rintro (e|rfl|rfl)
    · exact yz e.symm
    · exact hz (p.sub ha)
    · exact hz (p.sub hb)
  have sub : ({z,y,a,b} : Finset V) ⊆ {u,v,w} :=
    insert_subset (adj z xz) (insert_subset (adj y xy)
      (insert_subset (adj a xa) (singleton_subset_iff.mpr (adj b xb))))
  have bad := (card_le_card sub).trans sc
  rw [card_insert_of_notMem zne,card_insert_of_notMem yne,card_pair ab] at bad
  omega

def Hot (R : V → V → Prop) (H M : Finset V) (x : V) :=
  ∀ y, R x y → y ∈ M ∧ Twin R H M y

lemma incident (p : Phase R H S M) (hx : x ∈ M) (t : Twin R H M x)
    (ny : y ∉ H) (xy : R x y) : Hot R H M y := by
  obtain ⟨z,hz,ne,v,nv,xv,zv⟩ := t
  have eq := low_unique p hx ny nv xy xv
  subst v
  obtain ⟨a,_,b,_,_,edge⟩ := p.core.low _ ny
  have ends (w) (yw : R y w) : w = x ∨ w = z := by
    have x' := (edge x).mp (p.core.symm xy)
    have z' := (edge z).mp (p.core.symm zv)
    have w' := (edge w).mp yw
    grind
  intro w yw
  rcases ends w yw with e | e
  · subst w; exact ⟨hx,z,hz,ne,y,ny,xy,zv⟩
  · subst w; exact ⟨hz,x,hx,ne.symm,y,ny,zv,xy⟩

def Zero (R : V → V → Prop) (H M : Finset V) (x : V) : Prop :=
  (x ∈ M ∧ Twin R H M x) ∨ (x ∉ H ∧ ¬Hot R H M x)

def FourCol (R : V → V → Prop) (H M : Finset V) (x : V) : Prop :=
  (x ∈ M ∧ ¬Twin R H M x) ∨ (x ∉ H ∧ Hot R H M x)

lemma zero_clear (p : Phase R H S M) (hx : Zero R H M x) (hy : Zero R H M y)
    (xy : R x y) : False := by
  rcases hx with ⟨mx,tx⟩ | ⟨nx,bx⟩ <;> rcases hy with ⟨my,ty⟩ | ⟨ny,by'⟩
  · exact p.mark.indep x mx y my xy
  · exact by' (incident p mx tx ny xy)
  · exact bx (incident p my ty nx (p.core.symm xy))
  · exact ny (low_end p nx xy)

lemma four_clear (p : Phase R H S M) (hx : FourCol R H M x) (hy : FourCol R H M y)
    (e : Near R x y) : False := by
  rcases e with ⟨ne, xy | ⟨v,xv,yv⟩⟩
  · rcases hx with ⟨mx,tx⟩ | ⟨nx,bx⟩ <;> rcases hy with ⟨my,ty⟩ | ⟨ny,by'⟩
    · exact p.mark.indep x mx y my xy
    · exact tx (by' _ (p.core.symm xy)).2
    · exact ty (bx _ xy).2
    · exact ny (low_end p nx xy)
  · rcases hx with ⟨mx,tx⟩ | ⟨nx,bx⟩ <;> rcases hy with ⟨my,ty⟩ | ⟨ny,by'⟩
    · by_cases hv : v ∈ H
      · have sv := p.cl x (p.mark.sub mx) v hv xv
        exact (p.mark.paired x mx y my ne v sv xv yv).elim tx ty
      · exact tx ⟨y,my,ne,v,hv,xv,yv⟩
    · exact p.mark.indep _ mx _ (by' _ yv).1 xv
    · exact p.mark.indep _ my _ (bx _ xv).1 yv
    · exact ne (low_unique p (bx _ xv).1 nx ny (p.core.symm xv) (p.core.symm yv))

def lift (i : Fin 3) : Color := ⟨i.val+1, by omega⟩

lemma lift_inj : Function.Injective lift :=
  fun _ _ e => Fin.ext (Nat.succ.inj (congrArg Fin.val e))

noncomputable def paint (R : V → V → Prop) (H S M B : Finset V) (c : V → Fin 3)
    (x : V) : Color := by
  classical
  exact if x ∈ M then if Twin R H M x then 0 else 4
    else if x ∈ S then if x ∈ B then 1 else lift (c x)
    else if Hot R H M x then 4 else 0

variable {c : V → Fin 3}

lemma zero (xr : Region R H S x) (e : paint R H S M B c x = 0) :
    Zero R H M x := by
  classical
  unfold paint at e
  split at e
  · rename_i xm
    exact .inl ⟨xm,by simpa using e⟩
  · split at e
    · split at e
      · contradiction
      · have g := congrArg Fin.val e
        simp [lift] at g
    · rename_i ns
      exact .inr ⟨(xr.resolve_left ns).1,by simpa using e⟩

lemma four (xr : Region R H S x) (e : paint R H S M B c x = 4) : FourCol R H M x := by
  classical
  unfold paint at e
  split at e
  · rename_i xm
    exact .inl ⟨xm,by simpa using e⟩
  · split at e
    · split at e
      · contradiction
      · have g := congrArg Fin.val e
        simp only [lift] at g
        omega
    · rename_i ns
      exact .inr ⟨(xr.resolve_left ns).1,by simpa using e⟩

lemma ordinary [DecidableEq V] (nz : paint R H S M B c x ≠ 0)
    (nf : paint R H S M B c x ≠ 4) : x ∈ S \ M := by
  classical
  by_cases mx : x ∈ M
  · by_cases t : Twin R H M x
    · exact (nz (by simp [paint,mx,t])).elim
    · exact (nf (by simp [paint,mx,t])).elim
  by_cases sx : x ∈ S
  · exact mem_sdiff.mpr ⟨sx,mx⟩
  by_cases t : Hot R H M x
  · exact (nf (by simp [paint,mx,sx,t])).elim
  · exact (nz (by simp [paint,mx,sx,t])).elim

lemma nonzero_live (p : Phase R H S M) (sx : x ∈ S) (ny : y ∉ S) (e : Link R H x y) :
    paint R H S M B c x ≠ 0 := by
  intro eq
  rcases zero (.inl sx) eq with ⟨mx,t⟩ | ⟨nx,_⟩
  · obtain ⟨_,v,nv,xv,yv⟩ := e
    have my := (incident p mx t nv xv _ (p.core.symm yv)).1
    exact ny (p.mark.sub my)
  · exact nx (p.sub sx)

variable [DecidableEq V]

lemma conflict (p : Phase R H S M)
    (sep : ∀ x ∈ B, ∀ y ∈ S \ M, Near R x y → y ∈ B)
    (good : ∀ x ∈ (S \ M) \ B, ∀ y ∈ (S \ M) \ B, Near R x y → c x ≠ c y)
    (xr : Region R H S x) (yr : Region R H S y) (e : Near R x y)
    (nz : paint R H S M B c x ≠ 0) (eq : paint R H S M B c x = paint R H S M B c y) :
    x ∈ B ∧ y ∈ B := by
  have nf : paint R H S M B c x ≠ 4 :=
    fun ef => four_clear p (four xr ef) (four yr (eq.symm.trans ef)) e
  have ox := ordinary nz nf
  have oy := ordinary (eq ▸ nz : paint R H S M B c y ≠ 0)
    (eq ▸ nf : paint R H S M B c y ≠ 4)
  by_cases bx : x ∈ B
  · exact ⟨bx,sep _ bx _ oy e⟩
  have by' : y ∉ B := fun t => bx (sep _ t _ ox (reverse p e))
  have nx := mem_sdiff.mp ox
  have ny := mem_sdiff.mp oy
  have diff := good _ (mem_sdiff.mpr ⟨ox,bx⟩) _ (mem_sdiff.mpr ⟨oy,by'⟩) e
  apply False.elim
  apply diff
  apply lift_inj
  simpa [paint,nx.1,nx.2,ny.1,ny.2,bx,by'] using eq

lemma partial_ok (p : Phase R H S M) (sub : B ⊆ S \ M)
    (sep : ∀ x ∈ B, ∀ y ∈ S \ M, Near R x y → y ∈ B)
    (good : ∀ x ∈ (S \ M) \ B, ∀ y ∈ (S \ M) \ B, Near R x y → c x ≠ c y) :
    Partial R H S M B (paint R H S M B c) ∧
      (∀ x ∈ B, paint R H S M B c x = 1) := by
  classical
  have pending (x) (bx : x ∈ B) : paint R H S M B c x = 1 := by
    obtain ⟨sx,mx⟩ := mem_sdiff.mp (sub bx)
    simp [paint,sx,mx,bx]
  refine ⟨?_,pending⟩
  constructor
  · intro x y xr yr xy eq
    by_cases nz : paint R H S M B c x = 0
    · exact (zero_clear p (zero xr nz) (zero yr (eq.symm.trans nz)) xy).elim
    · have ne : x ≠ y := by rintro rfl; exact p.core.irr xy
      exact conflict p sep good xr yr ⟨ne,.inl xy⟩ nz eq
  · intro x y z xr yr xz yz nz eq ne
    exact conflict p sep good xr yr ⟨ne,.inr ⟨z,xz,yz⟩⟩ nz eq
  · exact fun _ sx _ _ ny e => nonzero_live p sx ny e
  · intro x bx v mv xv
    constructor
    · intro t
      refine ⟨by simp [paint,mv,t],?_⟩
      intro z nz vz
      have sz : z ∉ S := fun m => nz (p.sub m)
      have mz : z ∉ M := fun m => sz (p.mark.sub m)
      simp [paint,mz,sz,incident p mv t nz vz]
    · intro t
      refine ⟨by simp [paint,mv,t],?_⟩
      intro z nz vz
      have sz : z ∉ S := fun m => nz (p.sub m)
      have mz : z ∉ M := fun m => sz (p.mark.sub m)
      have cold : ¬Hot R H M z := fun hot => t (hot v (p.core.symm vz)).2
      simp [paint,mz,sz,cold]

end Initial
open Finset

theorem start {V : Type} [Fintype V] [DecidableEq V] {R : V → V → Prop} [DecidableRel R]
    {H S M B : Finset V} [DecidableRel (Near R)] (p : Phase R H S M)
    (sub : B ⊆ S \ M) (deg : ∀ x ∈ S \ M, ((S \ M).filter (Near R x)).card ≤ 3)
    (sep : ∀ x ∈ B, ∀ y ∈ S \ M, Near R x y → y ∈ B)
    (nok : ∀ t : Finset V, t ⊆ (S \ M) \ B → t.card = 4 → ¬ (↑t : Set V).Pairwise (Near R)) :
    ∃ f, Partial R H S M B f := by
  have small (x) (hx : x ∈ (S \ M) \ B) :
      (((S \ M) \ B).filter (Near R x)).card ≤ 3 :=
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (deg _ (mem_sdiff.mp hx).1)
  obtain ⟨c,good⟩ := brooks _ (Near R) (fun _ _ => Initial.reverse p)
    (fun _ e => e.1 rfl) small nok
  exact ⟨_,(Initial.partial_ok p sub sep good).1⟩

end Four

/-! Each of the three neighbours of an unmarked vertex can give at most
one other unmarked vertex at distance one or two. A four-clique therefore
uses all three neighbours, with a unique route to each of its three peers. -/
namespace Four
open Finset
variable {V : Type} {R : V → V → Prop} {H S M K : Finset V}
  {x y z u v w : V}

def Route (R : V → V → Prop) (x v y : V) : Prop :=
  x ≠ y ∧ R x v ∧ (v = y ∨ R y v)

theorem Route.near (a : Route R x v y) : Near R x y := by
  refine ⟨a.1,?_⟩
  rcases a.2.2 with rfl|h
  · exact .inl a.2.1
  · exact .inr ⟨v,a.2.1,h⟩

theorem Near.route (h : Near R x y) : ∃ v, Route R x v y := by
  rcases h with ⟨ne,e|⟨v,e,f⟩⟩
  · exact ⟨y,ne,e,.inl rfl⟩
  · exact ⟨v,ne,e,.inr f⟩

variable [DecidableEq V]
namespace Phase
variable (p : Phase R H S M)
include p

theorem route_unique (hx : x ∈ S \ M) (hy : y ∈ S \ M) (hz : z ∈ S \ M)
    (a : Route R x v y) (b : Route R x v z) : y = z := by
  obtain ⟨xs,xm⟩ := mem_sdiff.mp hx
  obtain ⟨ys,ym⟩ := mem_sdiff.mp hy
  obtain ⟨zs,zm⟩ := mem_sdiff.mp hz
  have xv := a.2.1
  have vx := p.core.symm xv
  rcases a.2.2 with rfl|e <;> rcases b.2.2 with h|k
  · exact h
  · exact (b.1 (p.mark.thin _ ys ym _ xs xm _ zs zm vx (p.core.symm k))).elim
  · subst v
    exact (a.1 (p.mark.thin _ zs zm _ xs xm _ ys ym vx (p.core.symm e))).elim
  · by_cases vh : v ∈ H
    · exact ((p.core.two _ vh _ (p.sub xs) _ (p.sub zs) _ (p.sub ys) vx
        (p.core.symm k) (p.core.symm e) b.1).resolve_left a.1.symm)
    obtain ⟨i,_,j,_,_,N⟩ := p.core.low _ vh
    have A := (N _).mp vx
    have B := (N _).mp (p.core.symm e)
    have C := (N _).mp (p.core.symm k)
    have := a.1
    have := b.1
    grind only

theorem routes {A : Finset V} (hx : x ∈ S \ M) (sub : A ⊆ S \ M)
    (near : ∀ y ∈ A, Near R x y) :
    ∃ g : V → V, (∀ y ∈ A, Route R x (g y) y) ∧ Set.InjOn g ↑A := by
  classical
  have pick (y) : ∃ v, y ∈ A → Route R x v y := by
    by_cases h : y ∈ A
    · obtain ⟨v,r⟩ := (near y h).route
      exact ⟨v,fun _ => r⟩
    · exact ⟨x,fun hy => (h hy).elim⟩
  choose g hg using pick
  refine ⟨g,hg,?_⟩
  intro y hy z hz eq
  exact p.route_unique hx (sub hy) (sub hz) (hg y hy) (eq.symm ▸ hg z hz)

theorem degree [DecidableRel (Near R)] (x) (hx : x ∈ S \ M) :
    ((S \ M).filter (Near R x)).card ≤ 3 := by
  let A := (S \ M).filter (Near R x)
  obtain ⟨g,hg,inj⟩ := p.routes (A := A) hx (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  obtain ⟨a,b,c,ab,ac,bc,h⟩ := p.core.high x (p.sub (mem_sdiff.mp hx).1)
  have sub : A.image g ⊆ ({a,b,c} : Finset V) := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    simpa only [mem_insert,mem_singleton] using (h _).mp (hg y hy).2.1
  have k := card_le_card sub
  rw [card_image_of_injOn inj] at k
  simpa [ab,ac,bc] using k

end Phase

structure Block (R : V → V → Prop) (S M K : Finset V) : Prop where
  sub : K ⊆ S \ M
  size : K.card = 4
  complete : (↑K : Set V).Pairwise (Near R)

namespace Block
variable (B : Block R S M K) (p : Phase R H S M)
include B
theorem memS (hx : x ∈ K) : x ∈ S := (mem_sdiff.mp (B.sub hx)).1
theorem off (hx : x ∈ K) : x ∉ M := (mem_sdiff.mp (B.sub hx)).2

include p

theorem fill (hx : x ∈ K) :
    ∃ g : V → V, (∀ y ∈ K, x ≠ y → Route R x (g y) y) ∧
    (∀ v, R x v → ∃ y ∈ K, x ≠ y ∧ g y = v) := by
  obtain ⟨g,hg,inj⟩ := p.routes (A := K.erase x) (B.sub hx)
    ((erase_subset _ _).trans B.sub)
    (fun y h => B.complete hx (mem_of_mem_erase h) (mem_erase.mp h).1.symm)
  obtain ⟨a,b,c,ab,ac,bc,N⟩ := p.core.high x (p.sub (B.memS hx))
  have sub : (K.erase x).image g ⊆ ({a,b,c} : Finset V) := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    simpa only [mem_insert,mem_singleton] using (N _).mp (hg y hy).2.1
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injOn inj, card_erase_of_mem hx,B.size]
    simp [ab,ac,bc])
  refine ⟨g,fun y hy xy => hg y (mem_erase.mpr ⟨xy.symm,hy⟩),?_⟩
  intro v hv
  have hm : v ∈ (K.erase x).image g := by
    rw [eq]
    simpa only [mem_insert,mem_singleton] using (N _).mp hv
  obtain ⟨y,hy,h⟩ := mem_image.mp hm
  exact ⟨y,mem_of_mem_erase hy,(mem_erase.mp hy).1.symm,h⟩

theorem step (hx : x ∈ K) (e : R x v) : ∃ y ∈ K, Route R x v y := by
  obtain ⟨g,h,k⟩ := B.fill p hx
  obtain ⟨y,hy,ne,rfl⟩ := k _ e
  exact ⟨y,hy,h _ hy ne⟩

theorem closed (hx : x ∈ K) (hy : y ∈ S \ M) (n : Near R x y) : y ∈ K := by
  obtain ⟨v,a⟩ := n.route
  obtain ⟨z,hz,b⟩ := B.step p hx a.2.1
  exact (p.route_unique (B.sub hx) (B.sub hz) hy b a) ▸ hz

theorem unique (hx : x ∈ K) (hy : y ∈ K) (h : Route R x u y) (k : Route R x v y) :
    u = v := by
  obtain ⟨g,Hg,kg⟩ := B.fill p hx
  have all (w : V) (t : Route R x w y) : g y = w := by
    obtain ⟨z,hz,ne,rfl⟩ := kg w t.2.1
    have := p.route_unique (B.sub hx) (B.sub hy) (B.sub hz) t (Hg z hz ne)
    rw [this]
  exact (all _ h).symm.trans (all _ k)

theorem common (hx : x ∈ K) (e : R x v) (hv : v ∉ K) :
    ∃ y ∈ K, x ≠ y ∧ R y v := by
  obtain ⟨y,hy,h⟩ := B.step p hx e
  exact ⟨y,hy,h.1,h.2.2.resolve_left (fun eq => hv (eq.symm ▸ hy))⟩

theorem mark (hx : x ∈ K) (e : R x v) (hv : v ∉ K) (h : v ∈ H) : v ∈ M := by
  by_contra hm
  exact hv (B.closed p hx (mem_sdiff.mpr ⟨p.cl _ (B.memS hx) _ h e,hm⟩)
    ⟨fun eq => hv (eq ▸ hx),.inl e⟩)

end Block
end Four

/-! Assemble the first phase by resolving the four-cliques one at a time.
Then add each remaining cycle to the painted region. -/
namespace Four
open Finset

theorem initial {V : Type} [Fintype V] [DecidableEq V] {R : V → V → Prop}
    [DecidableRel R] {H S M : Finset V} (p : Phase R H S M)
    (lift : ∀ (K B : Finset V) (f : V → Color), Block R S M K → K ⊆ B → B ⊆ S \ M →
      Partial R H S M B f → ∃ g, Partial R H S M (B \ K) g) :
    ∃ f, Painted R H S f := by
  classical
  have finish (B : Finset V) (full : ∀ x ∈ B, ∃ K, Block R S M K ∧ K ⊆ B ∧ x ∈ K)
      (f : V → Color) (q : Partial R H S M B f) : ∃ g, Painted R H S g := by
    induction B using Finset.strongInductionOn generalizing f with
    | _ B ih =>
      rcases B.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · refine ⟨f,⟨?_,?_⟩,q.live⟩
        · intro u v hu hv uv eq
          exact notMem_empty _ (q.edge hu hv uv eq).1
        · intro u v z hu hv uz vz pos eq
          by_contra ne
          exact notMem_empty _ (q.pair hu hv uz vz pos eq ne).1
      obtain ⟨K,k,sub,xk⟩ := full x hx
      have safe : B ⊆ S \ M := by
        intro y yb
        obtain ⟨J,j,_,yj⟩ := full y yb
        exact j.sub yj
      obtain ⟨g,t⟩ := lift K B f k sub safe q
      refine ih _ (sdiff_ssubset sub ⟨x,xk⟩) ?_ g t
      intro y hy
      obtain ⟨yb,yk⟩ := mem_sdiff.mp hy
      obtain ⟨J,j,js,yj⟩ := full _ yb
      refine ⟨J,j,?_,yj⟩
      intro z zj
      refine mem_sdiff.mpr ⟨js zj,fun zk => yk ?_⟩
      by_cases zy : z = y
      · exact zy ▸ zk
      exact k.closed p zk (j.sub yj) (j.complete zj yj zy)
  let B := (S \ M).filter (fun x => ∃ K, Block R S M K ∧ x ∈ K)
  have sub : B ⊆ S \ M := filter_subset _ _
  have all (K) (k : Block R S M K) : K ⊆ B :=
    fun _ xk => mem_filter.mpr ⟨k.sub xk,K,k,xk⟩
  have full (x) (hx : x ∈ B) : ∃ K, Block R S M K ∧ K ⊆ B ∧ x ∈ K := by
    obtain ⟨K,k,xk⟩ := (mem_filter.mp hx).2
    exact ⟨K,k,all K k,xk⟩
  have sep (x) (hx : x ∈ B) (y) (hy : y ∈ S \ M) (e : Near R x y) : y ∈ B := by
    obtain ⟨K,k,kb,xk⟩ := full x hx
    exact kb (k.closed p xk hy e)
  have nok (t : Finset V) (ht : t ⊆ (S \ M) \ B) (size : t.card = 4)
      (pair : (↑t : Set V).Pairwise (Near R)) : False := by
    have k : Block R S M t := ⟨ht.trans sdiff_subset,size,pair⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card by omega)
    exact (mem_sdiff.mp (ht hx)).2 (all t k hx)
  obtain ⟨f,q⟩ := start p sub p.degree sep nok
  exact finish B full f q

theorem all_regions {V : Type} [Fintype V] [DecidableEq V] {R : V → V → Prop}
    [DecidableRel R] {H : Finset V} (p : Core R H)
    (first : ∀ (S M : Finset V), Phase R H S M → ∃ f, Painted R H S f)
    (step : ∀ {S A : Finset V} {f : V → Color}, S ⊆ H → Closed R H S →
      A ⊆ H → Closed R H A → Disjoint A S → Circle R A →
      (∀ x ∈ A, ∀ y ∈ H, y ∉ S → Link R H x y → R x y) →
      Painted R H S f → ∃ g, Painted R H (S ∪ A) g) :
    ∃ f, Legal R (fun _ => True) f := by
  classical
  have sym : ∀ {x y}, Link R H x y → Link R H y x := by
    rintro x y ⟨ne,v,nv,xv,yv⟩
    exact ⟨ne.symm,v,nv,yv,xv⟩
  obtain ⟨S,M,P,d⟩ := marks p.toThin sym (fun e => e.1 rfl)
  obtain ⟨f,hf⟩ := first S M ⟨p,d.sub,d.closed,d.marks⟩
  let area (Q : Finset (Finset V)) := S ∪ Q.biUnion id
  have sub (Q) (hq : Q ⊆ P) : area Q ⊆ H := by
    apply union_subset d.sub
    intro x hx
    obtain ⟨A,ha,xa⟩ := mem_biUnion.mp hx
    exact d.inside _ (hq ha) xa
  have closed (Q) (hq : Q ⊆ P) : Closed R H (area Q) := by
    intro x hx y hy e
    rcases mem_union.mp hx with xs | xq
    · exact mem_union_left _ (d.closed _ xs _ hy e)
    obtain ⟨A,ha,xa⟩ := mem_biUnion.mp xq
    exact mem_union_right _ (mem_biUnion.mpr ⟨A,ha,d.stable _ (hq ha) _ xa _ hy e⟩)
  have paint (Q) (hq : Q ⊆ P) : ∃ g, Painted R H (area Q) g := by
    induction Q using Finset.induction_on with
    | empty => exact ⟨f,by simpa [area] using hf⟩
    | @insert A Q fresh ih =>
      obtain ⟨ap,qp⟩ := insert_subset_iff.mp hq
      obtain ⟨g,hg⟩ := ih qp
      have dis : Disjoint A (area Q) := by
        refine disjoint_union_right.mpr ⟨d.apart _ ap,disjoint_left.mpr ?_⟩
        intro x xa xq
        obtain ⟨B,bq,xb⟩ := mem_biUnion.mp xq
        have ne : A ≠ B := fun e => fresh (e.symm ▸ bq)
        exact disjoint_left.mp (show Disjoint A B from d.sep ap (qp bq) ne) xa xb
      have link (x) (xa : x ∈ A) (y) (yh : y ∈ H) (ny : y ∉ area Q) :=
        d.link A ap x xa y yh (fun ys => ny (mem_union_left _ ys))
      have eq : area (insert A Q) = area Q ∪ A := by
        simp [area,union_assoc,union_comm A]
      rw [eq]
      exact step (sub Q qp) (closed Q qp) (d.inside _ ap) (d.stable _ ap)
        dis (d.cycle _ ap) link hg
  obtain ⟨g,q⟩ := paint P (Subset.refl _)
  have eq : area P = H := by
    apply Subset.antisymm (sub P (Subset.refl _))
    intro x hx
    by_cases xs : x ∈ S
    · exact mem_union_left _ xs
    obtain ⟨A,ap,xa⟩ := d.cover x hx xs
    exact mem_union_right _ (mem_biUnion.mpr ⟨A,ap,xa⟩)
  rw [eq] at q
  have total (x : V) : Region R H H x := by
    by_cases xh : x ∈ H
    · exact .inl xh
    obtain ⟨a,ha,b,hb,_,edge⟩ := p.low x xh
    refine .inr ⟨xh,fun y xy => ?_⟩
    rcases (edge _).mp xy with rfl | rfl
    · exact ha
    · exact hb
  exact ⟨g,fun _ _ _ _ => q.legal.edge (total _) (total _),
    fun _ _ _ _ _ => q.legal.pair (total _) (total _)⟩

end Four
