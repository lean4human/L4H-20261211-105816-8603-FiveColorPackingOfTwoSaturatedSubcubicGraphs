import Structure
import Mathlib.Data.Finset.Powerset

/-!
A longest simple chain through a given vertex enumerates its component
when every degree is at most two. The only possible extra edge closes
the chain into a cycle.
-/
namespace Four.Marks
open Finset
variable {V : Type} {D : V → V → Prop} {H : Finset V}
  {x y : V} {f : ℕ → V} {k i j : ℕ}

private structure Line (D : V → V → Prop) (H : Finset V) (x : V) (k : ℕ)
    (f : ℕ → V) : Prop where
  hit : ∃ i ≤ k, f i = x
  inside : ∀ i ≤ k, f i ∈ H
  inj : ∀ i ≤ k, ∀ j ≤ k, f i = f j → i = j
  step : ∀ i < k, D (f i) (f (i+1))

private structure Long (D : V → V → Prop) (H : Finset V) (x : V) (k : ℕ)
    (f : ℕ → V) : Prop extends Line D H x k f where
  longest : ∀ j g, Line D H x j g → j ≤ k

private lemma Line.size [Fintype V] (p : Line D H x k f) : k < Fintype.card V := by
  let g : Fin (k+1) → V := fun i => f i.val
  have inj : Function.Injective g := fun i j eq =>
    Fin.ext (p.inj i (by omega) j (by omega) eq)
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at le
  omega

private lemma chooseLong [Fintype V] (D : V → V → Prop) (hx : x ∈ H) :
    ∃ k f, Long D H x k f := by
  classical
  let test := fun k => ∃ f, Line D H x k f
  have start : Line D H x 0 (fun _ => x) :=
    ⟨⟨0,le_rfl,rfl⟩, fun _ _ => hx,fun _ _ _ _ _ => by omega,fun _ h => by omega⟩
  obtain ⟨k,hk,m⟩ := ((range (Fintype.card V)).filter test).exists_max_image id
    ⟨0,mem_filter.mpr ⟨mem_range.mpr start.size,_,start⟩⟩
  obtain ⟨f,p⟩ := (mem_filter.mp hk).2
  exact ⟨k,f,p,fun j g h => m j (mem_filter.mpr ⟨mem_range.mpr h.size,g,h⟩)⟩

private lemma Long.reverse (p : Long D H x k f) (h : Thin D H) :
    Long D H x k (fun i => f (k-i)) := by
  obtain ⟨i,hi,e⟩ := p.hit
  refine ⟨⟨⟨k-i,by omega,by simpa [Nat.sub_sub_self hi] using e⟩,
    fun i _ => p.inside _ (by omega), ?_, ?_⟩,p.longest⟩
  · intro a ha b hb eq
    have := p.inj (k-a) (by omega) (k-b) (by omega) eq
    omega
  · intro j hj
    have s := h.symm (p.step (k-(j+1)) (by omega))
    rw [show k-(j+1)+1 = k-j by omega] at s
    exact s

private lemma Long.stop (p : Long D H x k f) (hy : y ∈ H) (dy : D (f k) y) :
    ∃ i ≤ k, f i = y := by
  by_contra! no
  let g := fun i => if i ≤ k then f i else y
  have on (i) (hi : i ≤ k) : g i = f i := ite_eq_left hi
  have off (i) (hi : ¬i ≤ k) : g i = y := ite_eq_right hi
  apply Nat.not_succ_le_self k
  apply p.longest _ g
  obtain ⟨i,hi,eq⟩ := p.hit
  refine ⟨⟨i,by omega,(on _ hi).trans eq⟩, ?_, ?_, ?_⟩
  · intro j _
    by_cases j' : j ≤ k
    · rw [on j j']; exact p.inside _ j'
    · rw [off j j']; exact hy
  · intro a ha b hb e
    by_cases ma : a ≤ k <;> by_cases mb : b ≤ k
    · exact p.inj _ ma _ mb ((on _ ma).symm.trans (e.trans (on _ mb)))
    · exact (no _ ma ((on _ ma).symm.trans (e.trans (off _ mb)))).elim
    · exact (no _ mb ((on _ mb).symm.trans (e.symm.trans (off _ ma)))).elim
    · omega
  · intro j hj
    by_cases a : j < k
    · rw [on j (by omega),on (j+1) (by omega)]
      exact p.step _ a
    · rw [show j = k by omega,on k le_rfl,off (k+1) (by omega)]
      exact dy

private lemma Line.middle (p : Line D H x k f) (h : Thin D H) (hi : 0 < i)
    (ik : i < k) (hy : y ∈ H) (dy : D (f i) y) : y = f (i-1) ∨ y = f (i+1) := by
  have prev := h.symm (p.step (i-1) (by omega))
  rw [show i-1+1 = i by omega] at prev
  exact h.two _ (p.inside _ ik.le) _ (p.inside _ (by omega)) _ (p.inside _ ik)
    _ hy prev (p.step i ik) dy (fun eq => by
      have := p.inj (i-1) (by omega) (i+1) ik eq
      omega)

private lemma Long.closed (p : Long D H x k f) (h : Thin D H) (ik : i ≤ k)
    (hy : y ∈ H) (dy : D (f i) y) : ∃ j ≤ k, f j = y := by
  by_cases e : i = k
  · subst i; exact p.stop hy dy
  by_cases e' : i = 0
  · subst i
    obtain ⟨j,hj,eq⟩ := (p.reverse h).stop hy (by simpa using dy)
    exact ⟨k-j,by omega,eq⟩
  rcases p.middle h (by omega) (by omega) hy dy with eq | eq
  · exact ⟨i-1,by omega,eq.symm⟩
  · exact ⟨i+1,by omega,eq.symm⟩

private lemma Line.chord (p : Line D H x k f) (h : Thin D H)
    (hi : i ≤ k) (hj : j ≤ k) (e : D (f i) (f j)) :
    i + 1 = j ∨ j + 1 = i ∨
      (2 ≤ k ∧ D (f 0) (f k) ∧ ((i = 0 ∧ j = k) ∨ (j = 0 ∧ i = k))) := by
  have ne : i ≠ j := by rintro rfl; exact h.irr e
  by_cases inside : 0 < i ∧ i < k
  · rcases p.middle h inside.1 inside.2 (p.inside _ hj) e with l | r
    · have := p.inj _ hj (i-1) (by omega) l; omega
    · have := p.inj _ hj (i+1) (by omega) r; omega
  by_cases inside' : 0 < j ∧ j < k
  · rcases p.middle h inside'.1 inside'.2 (p.inside _ hi) (h.symm e) with l | r
    · have := p.inj _ hi (j-1) (by omega) l; omega
    · have := p.inj _ hi (j+1) (by omega) r; omega
  by_cases big : 2 ≤ k
  · have ends : (i = 0 ∧ j = k) ∨ (j = 0 ∧ i = k) := by omega
    refine .inr (.inr ⟨big, ?_,ends⟩)
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact e
    · exact h.symm e
  · omega

/-- Numbering for a path, with terminal index k. -/
def Path (D : V → V → Prop) (A : Finset V) : Prop :=
  ∃ k : ℕ, ∃ f : ℕ → V,
    (∀ i ≤ k, ∀ j ≤ k, f i = f j → i = j) ∧
    (∀ x, x ∈ A ↔ ∃ i ≤ k, f i = x) ∧
    (∀ i ≤ k, ∀ j ≤ k, D (f i) (f j) ↔ i+1 = j ∨ j+1 = i)

theorem component [Fintype V] (h : Thin D H) (hx : x ∈ H) :
    ∃ A : Finset V, x ∈ A ∧ A ⊆ H ∧ Closed D H A ∧ (Path D A ∨ Circle D A) := by
  classical
  obtain ⟨k,f,p⟩ := chooseLong D hx
  let A := (range (k+1)).image f
  have mem (z) : z ∈ A ↔ ∃ i ≤ k, f i = z := by
    simp [A,mem_image,Nat.lt_succ_iff]
  refine ⟨A,(mem x).mpr p.hit, ?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := (mem y).mp hy
    exact p.inside _ hi
  · intro y hy z hz dy
    obtain ⟨i,hi,rfl⟩ := (mem y).mp hy
    exact (mem z).mpr (p.closed h hi hz dy)
  · have step (i j) (hi : i ≤ k) (hj : j ≤ k) (e : i+1 = j ∨ j+1 = i) :
        D (f i) (f j) := by
      rcases e with rfl | rfl
      · exact p.step _ hj
      · exact h.symm (p.step _ hi)
    by_cases cyc : 2 ≤ k ∧ D (f 0) (f k)
    · right
      let v := fun i : Fin (k+1) => f i.val
      refine ⟨k+1, by omega, v, fun i j e => Fin.ext (p.inj i (by omega) j (by omega) e),
        ?_,?_⟩
      · intro y
        rw [mem y]
        exact ⟨fun ⟨i,hi,e⟩ => ⟨⟨i,Nat.lt_succ_of_le hi⟩,e⟩,
          fun ⟨i,e⟩ => ⟨i.val,by omega,e⟩⟩
      · intro i j
        change D (f i.val) (f j.val) ↔ _
        unfold Around
        constructor
        · intro e
          have := p.chord h (i := i.val) (j := j.val) (by omega) (by omega) e
          omega
        · rintro (e | e | ⟨e,u⟩ | ⟨e,u⟩)
          · exact step _ _ (by omega) (by omega) (.inl e)
          · exact step _ _ (by omega) (by omega) (.inr e)
          · rw [e, Nat.succ.inj u]; exact cyc.2
          · rw [e, Nat.succ.inj u]; exact h.symm cyc.2
    · left
      refine ⟨k,f,p.inj,mem,fun i hi j hj => ⟨?_,step i j hi hj⟩⟩
      intro e
      rcases p.chord h hi hj e with a | a | ⟨big,closing,_⟩
      · exact .inl a
      · exact .inr a
      · exact (cyc ⟨big,closing⟩).elim

lemma circle_internal (c : Circle D H) (hx : x ∈ H) : Internal D H x := by
  obtain ⟨n,n3,v,inj,mem,edge⟩ := c
  obtain ⟨i,rfl⟩ := (mem x).mp hx
  have both : ∃ j k : Fin n, j ≠ k ∧ Around i j ∧ Around i k := by
    by_cases e : i.val = 0
    · refine ⟨⟨1,by omega⟩,⟨n-1,by omega⟩,?_⟩
      simp only [Around, ne_eq, Fin.ext_iff]
      omega
    by_cases u : i.val+1 = n
    · refine ⟨⟨0,by omega⟩,⟨n-2,by omega⟩,?_⟩
      simp only [Around, ne_eq, Fin.ext_iff, true_and]
      omega
    · refine ⟨⟨i.val-1,by omega⟩,⟨i.val+1,by omega⟩,?_⟩
      simp only [Around, ne_eq, Fin.ext_iff, true_or, and_true]
      omega
  obtain ⟨j,k,ne,a,b⟩ := both
  exact ⟨v j,(mem _).mpr ⟨j,rfl⟩,v k,(mem _).mpr ⟨k,rfl⟩,
    fun e => ne (inj e),(edge _ _).mpr a,(edge _ _).mpr b⟩

end Four.Marks

/-! On each path mark every third vertex, avoiding both endpoints.
Marks on distinct path components have no common neighbours. -/
namespace Four.Marks
open Finset

variable {V : Type} {D : V → V → Prop} {H A B M N : Finset V}

abbrev Plain (D : V → V → Prop) (A M : Finset V) := Marked D (fun _ _ => False) A M

lemma path_marks (p : Path D H) : ∃ M, Plain D H M := by
  classical
  obtain ⟨k,f,inj,mem,edge⟩ := p
  let r : ℕ := if k % 3 = 1 then 2 else 1
  have small : r < 3 := by unfold r; split <;> omega
  let M := H.filter fun x => ∃ i ≤ k, f i = x ∧ i % 3 = r
  have test (i : ℕ) (hi : i ≤ k) : f i ∈ M ↔ i % 3 = r := by
    rw [show f i ∈ M ↔ _ from mem_filter]
    constructor
    · rintro ⟨_,j,hj,eq,e⟩
      rw [inj _ hi _ hj eq.symm]
      exact e
    · exact fun e => ⟨(mem _).mpr ⟨i,hi,rfl⟩,i,hi,rfl,e⟩
  refine ⟨M,filter_subset _ _,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl,ir⟩ := (mem_filter.mp hx).2
    have bounds : 0 < i ∧ i < k := by
      unfold r at ir
      split at ir <;> omega
    have lo : i-1 ≤ k := by omega
    have up : i+1 ≤ k := by omega
    exact ⟨f (i-1),(mem _).mpr ⟨_,lo,rfl⟩,f (i+1),(mem _).mpr ⟨_,up,rfl⟩,
      fun eq => by have := inj _ lo _ up eq; omega,
      (edge _ hi _ lo).mpr (by omega),(edge _ hi _ up).mpr (by omega)⟩
  · intro x hx y hy e
    obtain ⟨i,hi,rfl,ir⟩ := (mem_filter.mp hx).2
    obtain ⟨j,hj,rfl,jr⟩ := (mem_filter.mp hy).2
    rw [edge _ hi _ hj] at e
    omega
  · intro x hx nx y hy ny z hz nz xy xz
    obtain ⟨i,hi,rfl⟩ := (mem _).mp hx
    obtain ⟨j,hj,rfl⟩ := (mem _).mp hy
    obtain ⟨a,ha,rfl⟩ := (mem _).mp hz
    rw [edge _ hi _ hj] at xy
    rw [edge _ hi _ ha] at xz
    rw [test _ hi] at nx
    rw [test _ hj] at ny
    rw [test _ ha] at nz
    apply congrArg f
    omega
  · intro x hx y hy ne z hz xz yz
    obtain ⟨i,hi,rfl,ir⟩ := (mem_filter.mp hx).2
    obtain ⟨j,hj,rfl,jr⟩ := (mem_filter.mp hy).2
    obtain ⟨a,ha,rfl⟩ := (mem _).mp hz
    rw [edge _ hi _ ha] at xz
    rw [edge _ hj _ ha] at yz
    exact (ne (congrArg f (by omega))).elim

lemma inside_mono {x : V} (i : Internal D A x) (sub : A ⊆ B) : Internal D B x := by
  obtain ⟨y,hy,z,hz,t⟩ := i
  exact ⟨y,sub hy,z,sub hz,t⟩

lemma inside_closed {x y : V} (h : Thin D H) (sub : A ⊆ H)
    (hx : x ∈ H) (i : Internal D A x) (hy : y ∈ H) (e : D x y) : y ∈ A := by
  obtain ⟨a,ha,b,hb,ne,xa,xb⟩ := i
  rcases h.two x hx a (sub ha) b (sub hb) y hy xa xb e ne with rfl | rfl
  · exact ha
  · exact hb

lemma restrict (h : Thin D H) (s : A ⊆ H) : Thin D A :=
  ⟨h.symm,h.irr,fun x hx a ha b hb c hc => h.two x (s hx) a (s ha) b (s hb) c (s hc)⟩

lemma join [DecidableEq V] (h : Thin D H) (p : Plain D A M) (q : Plain D B N)
    (no : ∀ x ∈ A, ∀ y ∈ B, ¬D x y) : Plain D (A ∪ B) (M ∪ N) := by
  have no' (x) (hx : x ∈ B) (y) (hy : y ∈ A) (e : D x y) := no y hy x hx (h.symm e)
  have a (x) (hx : x ∈ A) (y) (hy : y ∈ A ∪ B) (e : D x y) : y ∈ A :=
    (mem_union.mp hy).resolve_right (fun m => no _ hx _ m e)
  have b (x) (hx : x ∈ B) (y) (hy : y ∈ A ∪ B) (e : D x y) : y ∈ B :=
    (mem_union.mp hy).resolve_left (fun m => no' _ hx _ m e)
  refine ⟨union_subset_union p.sub q.sub,?_,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with t | t
    · exact inside_mono (p.internal _ t) subset_union_left
    · exact inside_mono (q.internal _ t) subset_union_right
  · intro x hx y hy
    rcases mem_union.mp hx with s | s <;> rcases mem_union.mp hy with t | t
    · exact p.indep x s y t
    · exact no x (p.sub s) y (q.sub t)
    · exact no' x (q.sub s) y (p.sub t)
    · exact q.indep x s y t
  · intro x hx nx y hy ny z hz nz xy xz
    simp only [mem_union,not_or] at nx ny nz
    rcases mem_union.mp hx with t | t
    · exact p.thin _ t nx.1 _ (a _ t _ hy xy) ny.1 _ (a _ t _ hz xz) nz.1 xy xz
    · exact q.thin _ t nx.2 _ (b _ t _ hy xy) ny.2 _ (b _ t _ hz xz) nz.2 xy xz
  · intro x hx y hy ne z hz xz yz
    rcases mem_union.mp hx with s | s <;> rcases mem_union.mp hy with t | t
    · simpa using p.paired _ s _ t ne _ (a _ (p.sub s) _ hz xz) xz yz
    · exact (no _ (p.sub s) _ (b _ (q.sub t) _ hz yz) xz).elim
    · exact (no' _ (q.sub s) _ (a _ (p.sub t) _ hz yz) xz).elim
    · simpa using q.paired _ s _ t ne _ (b _ (q.sub s) _ hz xz) xz yz

/-- Split off components one by one. Paths go into S and are marked,
while cycles remain in the family P. -/
theorem paths [Fintype V] [DecidableEq V] (h : Thin D H) :
    ∃ S M P, Layout D (fun _ _ => False) H S M P := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    rcases H.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · refine ⟨∅,∅,∅,?_,?_,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [Closed]
    obtain ⟨A,xa,sub,cl,t⟩ := component h hx
    obtain ⟨S,M,P,L⟩ := ih (H \ A) (sdiff_ssubset sub ⟨x,xa⟩) (restrict h sdiff_subset)
    have rest (y) (hy : y ∈ H \ A) (z) (hz : z ∈ H) (e : D y z) : z ∈ H \ A :=
      mem_sdiff.mpr ⟨hz,fun za => (mem_sdiff.mp hy).2
        (cl _ za _ (mem_sdiff.mp hy).1 (h.symm e))⟩
    have back : Closed D H S :=
      fun _ ys _ zh e => L.closed _ ys _ (rest _ (L.sub ys) _ zh e) e
    have stable (B) (hb : B ∈ P) : Closed D H B :=
      fun _ yb _ zh e => L.stable _ hb _ yb _ (rest _ (L.inside _ hb yb) _ zh e) e
    have outside (B) (hb : B ∈ P) : Disjoint B A :=
      disjoint_left.mpr fun _ yb => (mem_sdiff.mp (L.inside _ hb yb)).2
    have sub' : S ⊆ H := L.sub.trans sdiff_subset
    rcases t with path | cycle
    · obtain ⟨N,m⟩ := path_marks path
      have no (a) (ha : a ∈ A) (s) (hs : s ∈ S) (e : D a s) :=
        (mem_sdiff.mp (L.sub hs)).2 (cl _ ha _ (sub' hs) e)
      refine ⟨A ∪ S,N ∪ M,P,union_subset sub sub',?_,join h m L.marks no,
        ?_,fun B hb => (L.inside B hb).trans sdiff_subset,
        fun B hb => disjoint_union_right.mpr ⟨outside B hb,L.apart B hb⟩,
        L.sep,stable,L.cycle,by simp⟩
      · intro y hy z hz e
        rcases mem_union.mp hy with a | s
        · exact mem_union_left _ (cl _ a _ hz e)
        · exact mem_union_right _ (back _ s _ hz e)
      · intro y hy ny
        simp only [mem_union,not_or] at ny
        exact L.cover _ (mem_sdiff.mpr ⟨hy,ny.1⟩) ny.2
    · refine ⟨S,M,insert A P,sub',back,L.marks,?_,?_,?_,?_,?_,?_,by simp⟩
      · intro y hy ny
        by_cases ya : y ∈ A
        · exact ⟨A,mem_insert_self ..,ya⟩
        obtain ⟨B,hb,yb⟩ := L.cover _ (mem_sdiff.mpr ⟨hy,ya⟩) ny
        exact ⟨B,mem_insert_of_mem hb,yb⟩
      · intro B hb
        rcases mem_insert.mp hb with rfl | hp
        · exact sub
        · exact (L.inside _ hp).trans sdiff_subset
      · intro B hb
        rcases mem_insert.mp hb with rfl | hp
        · exact disjoint_left.mpr fun _ ya ys => (mem_sdiff.mp (L.sub ys)).2 ya
        · exact L.apart _ hp
      · rw [coe_insert]
        exact L.sep.insert fun B hb _ => (outside B hb).symm
      · intro B hb
        rcases mem_insert.mp hb with rfl | hp
        · exact cl
        · exact stable _ hp
      · intro B hb
        rcases mem_insert.mp hb with rfl | hp
        · exact cycle
        · exact L.cycle _ hp

end Four.Marks

/-!
Choose a maximal independent set of internal vertices such that every
chosen vertex has a link to another chosen vertex. After removing them
we only need to mark paths. The residual cycles have no links between
nonadjacent vertices, since both ends of such a link could be added.
-/
namespace Four
namespace Marks
open Finset

variable {V : Type} {D L : V → V → Prop} {H A S M : Finset V} {x y : V}

private structure Anchors (D L : V → V → Prop) (H A : Finset V) : Prop where
  sub : A ⊆ H
  inner : ∀ x ∈ A, Internal D H x
  ind : ∀ x ∈ A, ∀ y ∈ A, ¬D x y
  partner : ∀ x ∈ A, ∃ y ∈ A, L x y

private theorem anchors [DecidableEq V] (h : Thin D H) (symm : ∀ {x y}, L x y → L y x)
    (irr : ∀ {x}, ¬L x x) :
    ∃ A, Anchors D L H A ∧
      ∀ x ∈ H \ A, Internal D (H \ A) x →
      ∀ y ∈ H \ A, Internal D (H \ A) y → L x y → D x y := by
  classical
  have empty : Anchors D L H ∅ := by constructor <;> simp
  obtain ⟨A,ha,maxa⟩ := (H.powerset.filter (Anchors D L H)).exists_max_image card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty⟩⟩
  have p := (mem_filter.mp ha).2
  refine ⟨A,p,?_⟩
  intro x hx ix y hy iy l
  by_contra no
  have dx := mem_sdiff.mp hx
  have dy := mem_sdiff.mp hy
  have ne : x ≠ y := by rintro rfl; exact irr l
  have ax (a) (ha : a ∈ A) (e : D x a) :=
    (mem_sdiff.mp (inside_closed h sdiff_subset dx.1 ix (p.sub ha) e)).2 ha
  have ay (a) (ha : a ∈ A) (e : D y a) :=
    (mem_sdiff.mp (inside_closed h sdiff_subset dy.1 iy (p.sub ha) e)).2 ha
  have more : Anchors D L H (insert x (insert y A)) := by
    refine ⟨insert_subset dx.1 (insert_subset dy.1 p.sub),?_,?_,?_⟩
    · intro u hu
      simp only [mem_insert] at hu
      rcases hu with rfl | rfl | m
      · exact inside_mono ix sdiff_subset
      · exact inside_mono iy sdiff_subset
      · exact p.inner _ m
    · intro u hu v hv e
      simp only [mem_insert] at hu hv
      rcases hu with rfl | rfl | m <;> rcases hv with rfl | rfl | n
      · exact h.irr e
      · exact no e
      · exact ax _ n e
      · exact no (h.symm e)
      · exact h.irr e
      · exact ay _ n e
      · exact ax _ m (h.symm e)
      · exact ay _ m (h.symm e)
      · exact p.ind _ m _ n e
    · intro u hu
      simp only [mem_insert] at hu
      rcases hu with rfl | rfl | m
      · exact ⟨y,by simp,l⟩
      · exact ⟨x,by simp,symm l⟩
      · obtain ⟨t,ht,e⟩ := p.partner _ m
        exact ⟨t,by simp [ht],e⟩
  have bad := maxa _ (mem_filter.mpr ⟨mem_powerset.mpr more.sub,more⟩)
  rw [card_insert_of_notMem (by simp [ne,dx.2]),card_insert_of_notMem dy.2] at bad
  omega

private lemma Anchors.extend [DecidableEq V] (a : Anchors D L H A)
    (h : Thin D H) (s : S ⊆ H \ A) (p : Plain D S M) (cl : Closed D H (A ∪ S)) :
    Marked D L (A ∪ S) (A ∪ M) := by
  have sh : S ⊆ H := s.trans sdiff_subset
  have no (x) (hx : x ∈ M) (y) (hy : y ∈ A) (e : D x y) :=
    (mem_sdiff.mp (s (inside_closed h sh (sh (p.sub hx))
      (p.internal _ hx) (a.sub hy) e))).2 hy
  have part (x) (hx : x ∈ A ∪ S) (nx : x ∉ A ∪ M) : x ∈ S ∧ x ∉ M := by
    simp only [mem_union,not_or] at nx
    exact ⟨(mem_union.mp hx).resolve_left nx.1,nx.2⟩
  refine ⟨union_subset_union (Subset.refl _) p.sub,?_,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with u | u
    · obtain ⟨y,hy,z,hz,ne,xy,xz⟩ := a.inner _ u
      have xu : x ∈ A ∪ S := mem_union_left _ u
      exact ⟨y,cl _ xu _ hy xy,z,cl _ xu _ hz xz,ne,xy,xz⟩
    · exact inside_mono (p.internal _ u) subset_union_right
  · intro x hx y hy e
    rcases mem_union.mp hx with u | u <;> rcases mem_union.mp hy with v | v
    · exact a.ind _ u _ v e
    · exact no _ v _ u (h.symm e)
    · exact no _ u _ v e
    · exact p.indep _ u _ v e
  · intro x hx nx y hy ny z hz nz
    obtain ⟨sx,mx⟩ := part x hx nx
    obtain ⟨sy,my⟩ := part y hy ny
    obtain ⟨sz,mz⟩ := part z hz nz
    exact p.thin _ sx mx _ sy my _ sz mz
  · intro x hx y hy ne z hz xz yz
    rcases mem_union.mp hx with u | u
    · obtain ⟨w,hw,e⟩ := a.partner _ u
      exact .inl ⟨w,mem_union_left _ hw,e⟩
    rcases mem_union.mp hy with v | v
    · obtain ⟨w,hw,e⟩ := a.partner _ v
      exact .inr ⟨w,mem_union_left _ hw,e⟩
    have sz := (mem_union.mp hz).resolve_left (fun za => no _ u _ za xz)
    simpa using p.paired _ u _ v ne _ sz xz yz

end Marks
open Finset Marks

theorem marks {V : Type} [Fintype V] [DecidableEq V] {D L : V → V → Prop} {H : Finset V}
    (thin : Thin D H) (symm : ∀ {x y}, L x y → L y x) (irr : ∀ {x}, ¬L x x) :
    ∃ S M P, Layout D L H S M P := by
  obtain ⟨A,a,maxa⟩ := anchors thin symm irr
  obtain ⟨S,M,P,p⟩ := paths (restrict thin (show H \ A ⊆ H from sdiff_subset))
  have sh : S ⊆ H := p.sub.trans sdiff_subset
  have sub (B) (hb : B ∈ P) : B ⊆ H := (p.inside _ hb).trans sdiff_subset
  have rest (x) (hx : x ∈ H) (nx : x ∉ A ∪ S) : ∃ B ∈ P, x ∈ B := by
    simp only [mem_union,not_or] at nx
    exact p.cover _ (mem_sdiff.mpr ⟨hx,nx.1⟩) nx.2
  have apart (B) (hb : B ∈ P) : Disjoint B (A ∪ S) :=
    disjoint_union_right.mpr ⟨disjoint_left.mpr fun _ xb =>
      (mem_sdiff.mp (p.inside _ hb xb)).2,p.apart _ hb⟩
  have stable (B) (hb : B ∈ P) : Closed D H B :=
    fun _ xb _ yh e => inside_closed thin (sub _ hb)
      (sub _ hb xb) (circle_internal (p.cycle _ hb) xb) yh e
  have cl : Closed D H (A ∪ S) := by
    intro x hx y hy e
    by_contra ny
    obtain ⟨B,hb,yb⟩ := rest y hy ny
    exact disjoint_left.mp (apart B hb)
      (stable _ hb _ yb _ (union_subset a.sub sh hx) (thin.symm e)) hx
  refine ⟨A ∪ S,A ∪ M,P,union_subset a.sub sh,cl,
    a.extend thin p.sub p.marks cl,rest,sub,apart,p.sep,stable,p.cycle,?_⟩
  intro B hb x xb y yh ny l
  obtain ⟨C,hc,yc⟩ := rest y yh ny
  exact maxa x (p.inside _ hb xb)
    (inside_mono (circle_internal (p.cycle _ hb) xb) (p.inside _ hb))
    y (p.inside _ hc yc)
    (inside_mono (circle_internal (p.cycle _ hc) yc) (p.inside _ hc)) l

end Four
