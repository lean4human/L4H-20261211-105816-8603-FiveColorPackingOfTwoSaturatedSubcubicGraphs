import FirstRegion

/-! The six sides of a clique, including the intermediate vertices. -/
namespace Four
open Finset
variable {V : Type} {R : V → V → Prop} {H S M K : Finset V}
  {x y z u v w : V}

def Bead (R : V → V → Prop) (K : Finset V) (v : V) :=
  v ∉ K ∧ ∃ x ∈ K, R x v

def Zone (R : V → V → Prop) (K : Finset V) (v : V) :=
  v ∈ K ∨ Bead R K v

theorem zone_of (hx : x ∈ K) (e : R x v) : Zone R K v := by
  by_cases h : v ∈ K
  · exact .inl h
  exact .inr ⟨h,x,hx,e⟩

theorem low_end (p : Core R H) (hv : v ∉ H) (e : R v x) : x ∈ H := by
  obtain ⟨a,ha,b,hb,_,f⟩ := p.low v hv
  rcases (f _).mp e with rfl|rfl <;> assumption

theorem low_pair (p : Core R H) (hv : v ∉ H) (e : R x v) (e' : R y v)
    (xy : x ≠ y) (k : R v z) : z = x ∨ z = y := by
  obtain ⟨a,_,b,_,_,f⟩ := p.low v hv
  have := (f _).mp (p.symm e)
  have := (f _).mp (p.symm e')
  have := (f _).mp k
  grind only

variable [DecidableEq V]

structure Wiring (R : V → V → Prop) (H S M K : Finset V) where
  p : Phase R H S M
  block : Block R S M K
  next : V → V → V
  path : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → Route R x (next x y) y

theorem Block.wire (B : Block R S M K) (p : Phase R H S M) : Nonempty (Wiring R H S M K) := by
  classical
  have k (x y : V) : ∃ v, x ∈ K → y ∈ K → x ≠ y → Route R x v y := by
    by_cases h : x ∈ K ∧ y ∈ K ∧ x ≠ y
    · obtain ⟨v,e⟩ := (B.complete h.1 h.2.1 h.2.2).route
      exact ⟨v,fun _ _ _ => e⟩
    exact ⟨x,fun hx hy ne => (h ⟨hx,hy,ne⟩).elim⟩
  choose g hg using k
  exact ⟨p,B,g,fun x hx y hy => hg x y hx hy⟩

namespace Wiring
variable (W : Wiring R H S M K)
include W

theorem high (hx : x ∈ K) : x ∈ H := W.p.sub (W.block.memS hx)

theorem incident (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) : R x (W.next x y) :=
  (W.path _ hx _ hy ne).2.1

theorem first (hx : x ∈ K) (hy : y ∈ K) (q : Route R x v y) : W.next x y = v :=
  W.block.unique W.p hx hy (W.path _ hx _ hy q.1) q

theorem direct (hx : x ∈ K) (hy : y ∈ K) (e : R x y) : W.next x y = y :=
  W.first hx hy ⟨fun eq => W.p.core.irr (eq ▸ e),e,.inl rfl⟩

theorem via (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) (e : R x v) (k : R y v) :
    W.next x y = v := W.first hx hy ⟨ne,e,.inr k⟩

theorem from_next (hx : x ∈ K) (e : R x v) : ∃ y ∈ K, x ≠ y ∧ W.next x y = v := by
  obtain ⟨y,hy,h⟩ := W.block.step W.p hx e
  exact ⟨y,hy,h.1,W.first hx hy h⟩

theorem other (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) (e : ¬R x y) :
    W.next x y = W.next y x ∧ W.next x y ∉ K := by
  have a := W.path _ hx _ hy ne
  have t := a.2.2.resolve_left (fun h => e (h ▸ a.2.1))
  refine ⟨(W.via hy hx ne.symm t a.2.1).symm,fun h => ?_⟩
  have yv := W.p.core.symm t
  have vx := W.p.core.symm a.2.1
  exact ne (W.p.mark.thin _ (W.block.memS h) (W.block.off h)
    _ (W.block.memS hx) (W.block.off hx) _ (W.block.memS hy) (W.block.off hy) vx yv)

theorem bead_end (hv : Bead R K v) (e : R v z) (hz : z ∉ K) : v ∈ M ∧ z ∉ H := by
  obtain ⟨nv,x,hx,xv⟩ := hv
  obtain ⟨y,hy,xy,yv⟩ := W.block.common W.p hx xv nv
  by_cases vh : v ∈ H
  · refine ⟨W.block.mark W.p hx xv nv vh,fun zh => ?_⟩
    rcases W.p.core.two _ vh _ (W.high hx) _ (W.high hy) _ zh (W.p.core.symm xv)
      (W.p.core.symm yv) e xy with rfl|rfl <;> contradiction
  rcases low_pair W.p.core vh xv yv xy e with rfl|rfl <;> contradiction

theorem boundary (hv : Bead R K v) (e : R v z) (hz : z ∉ K) : ¬ Zone R K z := by
  obtain ⟨vm,zh⟩ := W.bead_end hv e hz
  rintro (h|⟨_,x,hx,xz⟩)
  · contradiction
  obtain ⟨y,hy,yv⟩ := W.block.common W.p hx xz hz
  rcases low_pair W.p.core zh xz yv.2 yv.1 (W.p.core.symm e) with rfl|rfl
  · exact W.block.off hx vm
  · exact W.block.off hy vm

theorem light (hx : x ∈ K) : ∃ v, v ∉ H ∧ R x v := by
  obtain ⟨a,b,c,ab,ac,bc,h⟩ := W.p.core.high x (W.high hx)
  have ea := (h a).mpr (.inl rfl)
  have eb := (h b).mpr (.inr (.inl rfl))
  have ec := (h c).mpr (.inr (.inr rfl))
  by_cases ha : a ∈ H
  · by_cases hb : b ∈ H
    · exact ⟨c, fun hc => (W.p.core.two _ (W.high hx) _ ha _ hb _ hc ea eb ec ab).elim
        ac.symm bc.symm,ec⟩
    exact ⟨b,hb,eb⟩
  exact ⟨a,ha,ea⟩

theorem k_no_link (hx : x ∈ K) (k : Link R H x y) : y ∈ K := by
  obtain ⟨ne,v,vh,e,g⟩ := k
  obtain ⟨z,hz,xz,zv⟩ := W.block.common W.p hx e (fun h => vh (W.high h))
  exact (low_pair W.p.core vh e zv xz (W.p.core.symm g)).elim
    (fun eq => (ne eq.symm).elim) (fun eq => eq.symm ▸ hz)

noncomputable def tag (x y : V) : Fin 4 := by
  classical
  exact if R x y then 0 else if W.next x y ∉ H then 1 else
    if Twin R H M (W.next x y) then 2 else 3

theorem tag_direct : W.tag x y = 0 ↔ R x y := by
  classical
  unfold tag
  split_ifs <;> simp_all

theorem tag_sym (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) : W.tag x y = W.tag y x := by
  classical
  by_cases e : R x y
  · exact (W.tag_direct.mpr e).trans (W.tag_direct.mpr (W.p.core.symm e)).symm
  have k : ¬ R y x := fun h => e (W.p.core.symm h)
  simp [tag,e,k,(W.other hx hy ne e).1]

theorem through (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y)
    (e : R x v) (g : R y v) : ¬ R x y := by
  intro h
  have q := (W.direct hx hy h).symm.trans (W.via hx hy ne e g)
  exact W.p.core.irr (q ▸ g)

theorem marked_tag (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) (vm : v ∈ M)
    (e : R x v) (g : R y v) :
    (Twin R H M v → W.tag x y = 2) ∧ (¬Twin R H M v → W.tag x y = 3) := by
  classical
  have vh := W.p.sub (W.p.mark.sub vm)
  simp [tag,W.through hx hy ne e g,W.via hx hy ne e g,vh]

theorem t3 (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) (t : W.tag x y = 3) :
    W.next x y ∈ M ∧ ¬Twin R H M (W.next x y) := by
  classical
  have h : ¬R x y ∧ W.next x y ∈ H ∧ ¬Twin R H M (W.next x y) := by
    unfold tag at t
    split_ifs at t <;> first | contradiction | exact ⟨by assumption,by assumption,by assumption⟩
  exact ⟨W.block.mark W.p hx (W.incident hx hy ne) (W.other hx hy ne h.1).2 h.2.1,h.2.2⟩

theorem board : Board K W.tag := by
  refine ⟨W.block.size,fun _ hx _ hy => W.tag_sym hx hy,?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,nv,xv⟩ := W.light hx
    obtain ⟨y,hy,ne,g⟩ := W.block.common W.p hx xv (fun k => nv (W.high k))
    refine ⟨y,hy,ne,?_⟩
    simp [tag,W.through hx hy ne xv g,W.via hx hy ne xv g,nv]
  · intro x hx y hy z hz _ _ u v
    exact W.p.mark.thin _ (W.block.memS hx) (W.block.off hx)
      _ (W.block.memS hy) (W.block.off hy) _ (W.block.memS hz) (W.block.off hz)
      (W.tag_direct.mp u) (W.tag_direct.mp v)
  · intro x hx y hy z hz xy xz ty tz
    obtain ⟨m,a⟩ := W.t3 hx hy xy ty
    obtain ⟨n,b⟩ := W.t3 hx hz xz tz
    have eq : W.next x y = W.next x z := by
      by_contra ne
      exact (W.p.mark.paired _ m _ n ne _ (W.block.memS hx)
        (W.p.core.symm (W.incident hx hy xy)) (W.p.core.symm (W.incident hx hz xz))).elim a b
    exact W.p.route_unique (W.block.sub hx) (W.block.sub hy) (W.block.sub hz)
      (W.path _ hx _ hy xy) (eq.symm ▸ W.path _ hx _ hz xz)

end Wiring
end Four

/-! A marked vertex can change from zero to a positive colour. Exclude
the current colour across its unique low neighbour. -/
namespace Four
open Finset
variable {V : Type} {R : V → V → Prop} {H S M K B : Finset V}
  {x y z u v w i j : V} {f g c : V → Color} {b : V → V → Color}

theorem unique_link (p : Phase R H S M) (hm : v ∈ M)
    (u₁ : Link R H v x) (u₂ : Link R H v y) : x = y := by
  obtain ⟨vx,a,ha,va,xa⟩ := u₁
  obtain ⟨vy,d,hd,vd,yd⟩ := u₂
  obtain rfl := Initial.low_unique p hm ha hd va vd
  exact ((low_pair p.core ha va xa vx (p.core.symm yd)).resolve_left vy.symm).symm

noncomputable def forbidden (R : V → V → Prop) (H : Finset V) (f : V → Color) (v : V) :
    Color := by
  classical
  exact if h : ∃ y, Link R H v y then f h.choose else 0

theorem forbid_eq (p : Phase R H S M) (hm : v ∈ M) (e : Link R H v y) :
    forbidden R H f v = f y := by
  classical
  have h : ∃ y, Link R H v y := ⟨y,e⟩
  unfold forbidden
  rw [dite_eq_left h, unique_link p hm h.choose_spec e]

variable [DecidableEq V]

namespace Wiring
variable (W : Wiring R H S M K)

noncomputable def ban (f : V → Color) (x y : V) : Color := by
  classical
  exact if R x y then 0 else forbidden R H f (W.next x y)

theorem ban_sym (f : V → Color) (x) (hx : x ∈ K) (y) (hy : y ∈ K) (ne : x ≠ y) :
    W.ban f x y = W.ban f y x := by
  classical
  by_cases h : R x y
  · simp [ban,h,W.p.core.symm h]
  have k : ¬ R y x := fun a => h (W.p.core.symm a)
  simp [ban,h,k,(W.other hx hy ne h).1]

include W
theorem endpoints (hv : Bead R K v) (e : R x v) (hx : x ∈ K) :
    ∃ y ∈ K, x ≠ y ∧ R y v := W.block.common W.p hx e hv.1

theorem same_ends (hx : x ∈ K) (hy : y ∈ K) (hi : i ∈ K) (hj : j ∈ K)
    (ne : x ≠ y) (nk : i ≠ j) (ex : R x v) (ey : R y v) (ei : R i v) (ej : R j v) :
    (x = i ∧ y = j) ∨ (x = j ∧ y = i) := by
  have unique (w) (hw : w ∈ K) (ew : R w v) (nw : x ≠ w) : y = w :=
    W.p.route_unique (W.block.sub hx) (W.block.sub hy) (W.block.sub hw)
      ⟨ne,ex,.inr ey⟩ ⟨nw,ex,.inr ew⟩
  by_cases a : x = i
  · exact .inl ⟨a,unique j hj ej (a ▸ nk)⟩
  have h' := unique i hi ei a
  by_cases h : x = j
  · exact .inr ⟨h,h'⟩
  exact (nk (h'.symm.trans (unique j hj ej h))).elim

/-- Realize an assignment to the abstract sides on the actual vertices. -/
structure Fits (f : V → Color) (b : V → V → Color) (c g : V → Color) : Prop where
  inside : ∀ x ∈ K, g x = c x
  sides : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → g (W.next x y) = b x y
  rest : ∀ z, ¬ Zone R K z → g z = f z

theorem fit (patch : Patch K W.tag (W.ban f) b c) : ∃ g, W.Fits f b c g := by
  classical
  have pick (v : V) : ∃ d, (v ∈ K → d = c v) ∧ (¬Zone R K v → d = f v) ∧
      ∀ x ∈ K, ∀ y ∈ K, x ≠ y → W.next x y = v → d = b x y := by
    by_cases hv : v ∈ K
    · refine ⟨c v,fun _ => rfl,fun h => (h (.inl hv)).elim,?_⟩
      intro x hx y hy xy eq
      have e : R x y := by
        by_contra n
        exact (W.other hx hy xy n).2 (eq.symm ▸ hv)
      have yv := (W.direct hx hy e).symm.trans eq
      exact (congrArg c yv).symm.trans (patch.direct _ hx _ hy xy (W.tag_direct.mpr e)).symm
    by_cases h : Bead R K v
    · obtain ⟨i,hi,ei⟩ := h.2
      obtain ⟨j,hj,ij,ej⟩ := W.endpoints h ei hi
      refine ⟨b i j,fun a => (hv a).elim,fun n => (n (.inr h)).elim,?_⟩
      intro x hx y hy xy eq
      have ex := W.path _ hx _ hy xy
      rw [eq] at ex
      have ey := ex.2.2.resolve_left (fun e => hv (e.symm ▸ hy))
      rcases W.same_ends hi hj hx hy ij xy ei ej ex.2.1 ey with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact patch.sym _ hi _ hj ij (mt W.tag_direct.mp (W.through hi hj ij ei ej))
    refine ⟨f v,fun a => (hv a).elim,fun _ => rfl,?_⟩
    intro x hx y hy xy eq
    exact (h ⟨hv,x,hx,eq ▸ W.incident hx hy xy⟩).elim
  choose g hg using pick
  exact ⟨g,fun x => (hg x).1,fun x hx y hy xy => (hg _).2.2 x hx y hy xy rfl,
    fun z => (hg z).2.1⟩

structure Change (B : Finset V) (f g : V → Color) (b : V → V → Color)
    (c : V → Color) : Prop where
  sub : K ⊆ B
  small : B ⊆ S \ M
  part : Partial R H S M B f
  fit : W.Fits f b c g
  patch : Patch K W.tag (W.ban f) b c

end Wiring
end Four

/-! Insert a four-clique colouring and check the boundary of the change. -/
namespace Four.Wiring.Change
open Finset
variable {V : Type} [DecidableEq V] {R : V → V → Prop} {H S M K B : Finset V}
  {x y z u v w i j : V} {f g c : V → Color} {b : V → V → Color}
  {W : Wiring R H S M K} (d : W.Change B f g b c)
include d

theorem at_vertex (hx : x ∈ K) (e : R x v) : g x ≠ g v := by
  obtain ⟨y,hy,ne,rfl⟩ := W.from_next hx e
  rw [d.fit.inside _ hx,d.fit.sides _ hx _ hy ne]
  exact d.patch.edge _ hx _ hy ne

theorem around (hz : z ∈ K) (e : R x z) (k : R y z) (pos : g x ≠ 0) (eq : g x = g y) :
    x = y := by
  obtain ⟨i,hi,zi,rfl⟩ := W.from_next hz (W.p.core.symm e)
  obtain ⟨j,hj,zj,rfl⟩ := W.from_next hz (W.p.core.symm k)
  rw [d.fit.sides _ hz _ hi zi] at pos eq
  rw [d.fit.sides _ hz _ hj zj] at eq
  exact congrArg (W.next z) (d.patch.pair _ hz _ hi _ hj zi zj pos eq)

theorem mark_colors (hx : x ∈ K) (vm : v ∈ M) (e : R x v) :
    (Twin R H M v → g x ≠ 4 ∧ g v ≠ 4 ∧ (g v ≠ 0 → g v ≠ forbidden R H f v)) ∧
    (¬Twin R H M v → g v = 4) := by
  classical
  obtain ⟨y,hy,ne,k⟩ := W.block.common W.p hx e (fun h => W.block.off h vm)
  have t := W.marked_tag hx hy ne vm e k
  have h := d.fit.sides _ hx _ hy ne
  rw [W.via hx hy ne e k] at h
  rw [d.fit.inside _ hx,h]
  refine ⟨fun a => ?_,fun a => d.patch.stay _ hx _ hy ne (t.2 a)⟩
  simpa only [Wiring.ban,ite_eq_right (W.through hx hy ne e k),W.via hx hy ne e k]
    using d.patch.move _ hx _ hy ne (t.1 a)

theorem outer_edge (hv : Bead R K v) (hz : z ∉ K) (e : R v z) : g v ≠ g z := by
  have h := W.bead_end hv e hz
  obtain ⟨x,hx,k⟩ := hv.2
  have old := d.part.keep _ (d.sub hx) _ h.1 k
  have new := d.mark_colors hx h.1 k
  rw [d.fit.rest z (W.boundary hv e hz)]
  by_cases t : Twin R H M v
  · rw [(old.1 t).2 _ h.2 e]
    exact (new.1 t).2.1
  · rw [(old.2 t).2 _ h.2 e,new.2 t]
    decide

theorem outer_pair (hz : Bead R K z) (hx : x ∈ K) (hy : y ∉ K)
    (e : R x z) (k : R y z) (pos : g y ≠ 0) : g x ≠ g y := by
  have zy := W.p.core.symm k
  have h := W.bead_end hz zy hy
  have old := d.part.keep _ (d.sub hx) _ h.1 e
  rw [d.fit.rest y (W.boundary hz zy hy)] at pos ⊢
  by_cases t : Twin R H M z
  · rw [(old.1 t).2 _ h.2 zy]
    exact ((d.mark_colors hx h.1 e).1 t).1
  exact (pos ((old.2 t).2 _ h.2 zy)).elim

theorem distinct_moves (hx : Bead R K x) (hy : Bead R K y)
    (mx : x ∈ M) (my : y ∈ M) (tx : Twin R H M x) (ty : Twin R H M y)
    (pos : g x ≠ 0) (eq : g x = g y) : x = y := by
  obtain ⟨i,hi,ix⟩ := hx.2
  obtain ⟨j,hj,ij,jx⟩ := W.endpoints hx ix hi
  obtain ⟨u,hu,uy⟩ := hy.2
  obtain ⟨v,hv,uv,vy⟩ := W.endpoints hy uy hu
  have t := (W.marked_tag hi hj ij mx ix jx).1 tx
  have r := (W.marked_tag hu hv uv my uy vy).1 ty
  have a := W.via hi hj ij ix jx
  have k := W.via hu hv uv uy vy
  have f₁ := d.fit.sides _ hi _ hj ij
  have f₂ := d.fit.sides _ hu _ hv uv
  rw [a] at f₁
  rw [k] at f₂
  rw [f₁] at pos eq
  rw [f₂] at eq
  rcases d.patch.distinct _ hi _ hj _ hu _ hv ij uv t r pos eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a.symm.trans k
  · exact a.symm.trans (W.via hi hj ij vy uy)

theorem linked (hx : Bead R K x) (hz : ¬Zone R K z)
    (ux : Region R H S x) (uy : Region R H S y) (e : R x z) (k : R y z)
    (ne : x ≠ y) (pos : g x ≠ 0) (eq : g x = g y) : False := by
  have nz : z ∉ K := fun h => hz (.inl h)
  have ny : y ∉ K := fun h => hz (zone_of h k)
  obtain ⟨mx,zh⟩ := W.bead_end hx e nz
  have L : Link R H x y := ⟨ne,z,zh,e,k⟩
  by_cases by' : Bead R K y
  · have my := (W.bead_end by' k nz).1
    exact ne (d.distinct_moves hx by' mx my ⟨y,my,L⟩
      ⟨x,mx,ne.symm,z,zh,k,e⟩ pos eq)
  rw [d.fit.rest y (not_or.mpr ⟨ny,by'⟩)] at eq
  obtain ⟨i,hi,a⟩ := hx.2
  have h := d.mark_colors hi mx a
  by_cases t : Twin R H M x
  · exact (h.1 t).2.2 pos (eq.trans (forbid_eq W.p mx L).symm)
  have old := ((d.part.keep _ (d.sub hi) _ mx a).2 t).1
  rw [h.2 t, ← old] at pos eq
  exact (mem_sdiff.mp (d.small (d.part.pair ux uy e k pos eq ne).1)).2 mx

theorem edges (hx : Region R H S x) (hy : Region R H S y)
    (e : R x y) (eq : g x = g y) : x ∈ B \ K ∧ y ∈ B \ K := by
  have nx : x ∉ K := fun h => d.at_vertex h e eq
  have ny : y ∉ K := fun h => d.at_vertex h (W.p.core.symm e) eq.symm
  have ex := d.fit.rest x (not_or.mpr ⟨nx, fun h => d.outer_edge h ny e eq⟩)
  have ey := d.fit.rest y (not_or.mpr
    ⟨ny, fun h => d.outer_edge h nx (W.p.core.symm e) eq.symm⟩)
  rw [ex,ey] at eq
  have m := d.part.edge hx hy e eq
  exact ⟨mem_sdiff.mpr ⟨m.1,nx⟩,mem_sdiff.mpr ⟨m.2,ny⟩⟩

theorem pairs (hx : Region R H S x) (hy : Region R H S y)
    (e : R x z) (k : R y z) (pos : g x ≠ 0) (eq : g x = g y) (ne : x ≠ y) :
    x ∈ B \ K ∧ y ∈ B \ K := by
  have py : g y ≠ 0 := eq ▸ pos
  by_cases hz : Zone R K z
  · exfalso
    rcases hz with hz|hz
    · exact ne (d.around hz e k pos eq)
    by_cases xk : x ∈ K
    · by_cases yk : y ∈ K
      · rw [d.fit.inside _ xk] at pos eq
        rw [d.fit.inside _ yk] at eq
        exact d.patch.diff _ xk _ yk ne pos eq
      exact d.outer_pair hz xk yk e k py eq
    by_cases yk : y ∈ K
    · exact d.outer_pair hz yk xk k e pos eq.symm
    have zv := (W.bead_end hz (W.p.core.symm e) xk).1
    exact ne (Initial.low_unique W.p zv (W.bead_end hz (W.p.core.symm e) xk).2
      (W.bead_end hz (W.p.core.symm k) yk).2 (W.p.core.symm e) (W.p.core.symm k))
  have nx : x ∉ K := fun h => hz (zone_of h e)
  have ny : y ∉ K := fun h => hz (zone_of h k)
  have ex := d.fit.rest x (not_or.mpr ⟨nx,fun h => d.linked h hz hx hy e k ne pos eq⟩)
  have ey := d.fit.rest y (not_or.mpr ⟨ny,fun h => d.linked h hz hy hx k e ne.symm py eq.symm⟩)
  rw [ex] at eq pos
  rw [ey] at eq
  have m := d.part.pair hx hy e k pos eq ne
  exact ⟨mem_sdiff.mpr ⟨m.1,nx⟩,mem_sdiff.mpr ⟨m.2,ny⟩⟩

theorem alive (hx : x ∈ S) (hy : y ∈ H) (ny : y ∉ S) (h : Link R H x y) :
    g x ≠ 0 := by
  by_cases q : Zone R K x
  · rcases q with xk|b'
    · exact (ny (W.block.memS (W.k_no_link xk h))).elim
    obtain ⟨i,hi,e⟩ := b'.2
    have mx := W.block.mark W.p hi e b'.1 (W.p.sub hx)
    have nt : ¬ Twin R H M x := by
      rintro ⟨u,hu,link⟩
      exact ny ((unique_link W.p mx link h) ▸ W.p.mark.sub hu)
    rw [(d.mark_colors hi mx e).2 nt]
    decide
  rw [d.fit.rest _ q]
  exact d.part.live _ hx _ hy ny h

theorem repaired : Partial R H S M (B \ K) g := by
  refine ⟨fun _ _ => d.edges,fun _ _ _ => d.pairs,fun _ hx _ => d.alive hx,?_⟩
  intro x hx v vm e
  obtain ⟨xb,nx⟩ := mem_sdiff.mp hx
  have xh := W.p.sub (mem_sdiff.mp (d.small xb)).1
  have nv : v ∉ K := fun k => W.block.off k vm
  have out : ¬ Zone R K v := not_or.mpr
    ⟨nv,fun q => (W.bead_end q (W.p.core.symm e) nx).2 xh⟩
  have fv := d.fit.rest _ out
  have low (z) (zh : z ∉ H) (ez : R v z) : g z = f z := by
    apply d.fit.rest
    exact not_or.mpr ⟨fun k => zh (W.high k),
      fun q => (W.bead_end q (W.p.core.symm ez) nv).2 (W.p.sub (W.p.mark.sub vm))⟩
  rw [fv]
  obtain ⟨u,w⟩ := d.part.keep _ xb _ vm e
  exact ⟨fun t => ⟨(u t).1,fun z h k => (low z h k).trans ((u t).2 z h k)⟩,
    fun t => ⟨(w t).1,fun z h k => (low z h k).trans ((w t).2 z h k)⟩⟩

end Four.Wiring.Change
