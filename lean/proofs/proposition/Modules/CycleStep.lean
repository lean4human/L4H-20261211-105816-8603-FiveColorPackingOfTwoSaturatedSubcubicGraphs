import CycleData

/-! In the exceptional five-cycle we need one different reservation.
If no spare color remains at the old end, the old end itself can be recolored zero. -/
namespace Four.Extension

variable {V : Type} {R : V → V → Prop} {H S A : Finset V}
  {b c f p q : V → Color} {k x y z : V}

def Future (R : V → V → Prop) (H S A : Finset V) (f : V → Color) :=
  ∀ x ∈ S, ∀ y ∈ H, y ∉ S → y ∉ A → Link R H x y → f x ≠ 0

def Slot (R : V → V → Prop) (H S : Finset V) (b : V → Color) (y : V) (t : Color) :=
  t ≠ 0 ∧ t ≠ b y ∧ ∀ w, Region R H S w → R y w → t ≠ b w

structure Guard (R : V → V → Prop) (H S A : Finset V) (b p q : V → Color) : Prop where
  legal : Legal R (Region R H S) b
  live : Future R H S A b
  face : ∀ ⦃x y z⦄, Entry R H S A x y z → (p x = b y ∨ b y = 0) ∧ Slot R H S b y (q x)
  diff : ∀ ⦃x u y z w⦄, Entry R H S A x y z → Entry R H S A u y w → x ≠ u → q x ≠ q u

theorem Book.guard (bk : Book R H S A A f p q) (paint : Painted R H S f) :
    Guard R H S A f p q := by
  refine ⟨paint.legal, fun i hi j hj ns _ => paint.live i hi j hj ns, ?_, ?_⟩
  · intro x y z e
    obtain ⟨eq,avoid⟩ := bk.face e.new e
    obtain ⟨_,hn,hne⟩ := bk.pos x e.new
    exact ⟨.inl eq,hn,eq ▸ hne.symm,avoid⟩
  · intro x u y z w e e'
    exact bk.diff e.new e'.new e e'

private theorem all_lit (h : Scene R H S A) (e : Entry R H S A k y z)
    (f : V → Color) (r : Color) (hn : ¬ ∃ t, t ≠ r ∧ Slot R H S f y t) :
    ∀ w, R y w → w ≠ z → Region R H S w ∧ f w ≠ 0 := by
  have forced (u v : V) (hh : ∀ w, R y w → w = z ∨ w = u ∨ w = v) :
      Region R H S u ∧ f u ≠ 0 := by
    by_contra hh'
    obtain ⟨t,ht,hr,hf,hv⟩ := RingProof.avoid r (f y) (f v)
    refine hn ⟨t,hr,ht,hf,?_⟩
    intro w hw hy
    rcases hh w hy with rfl | rfl | rfl
    · exact (h.uncovered e.new e.low e.left hw).elim
    · exact fun he => hh' ⟨hw,he ▸ ht⟩
    · exact hv
  obtain ⟨u,v,_,_,_,_,_,ho⟩ := h.other (h.ss e.old) e.right
  intro w hw hne
  rcases (ho w hw).resolve_left hne with rfl | rfl
  · exact forced _ v ho
  · exact forced _ u (fun t ht => (ho t ht).imp_right Or.symm)

variable [DecidableEq V]

private theorem blank_legal (h : Scene R H S A) (e : Entry R H S A k y z)
    (paint : Painted R H S f)
    (lit : ∀ w, R y w → w ≠ z → Region R H S w ∧ f w ≠ 0) :
    Legal R (Region R H S) (Function.update f y 0) := by
  have lit' (w : V) (hw : Region R H S w) (he : R y w) : f w ≠ 0 := by
    have hwz : w ≠ z := by
      rintro rfl
      exact h.uncovered e.new e.low e.left hw
    exact (lit w he hwz).2
  constructor
  · intro i j hi hj hij
    by_cases hiy : i = y
    · subst i
      have hjy : j ≠ y := by rintro rfl; exact h.irr hij
      rw [Function.update_self, Function.update_of_ne hjy]
      exact (lit' j hj hij).symm
    · rw [Function.update_of_ne hiy]
      by_cases hjy : j = y
      · subst j
        rw [Function.update_self]
        exact lit' i hi (h.symm hij)
      · rw [Function.update_of_ne hjy]
        exact paint.legal.edge hi hj hij
  · intro i j w hi hj ei ej hn eq
    have hiy : i ≠ y := by rintro rfl; simp at hn
    have hjy : j ≠ y := by
      rintro rfl
      exact hn (eq.trans (Function.update_self ..))
    rw [Function.update_of_ne hiy] at hn eq
    rw [Function.update_of_ne hjy] at eq
    exact paint.legal.pair hi hj ei ej hn eq

private theorem blank_live (h : Scene R H S A) (e : Entry R H S A k y z)
    (paint : Painted R H S f)
    (lit : ∀ w, R y w → w ≠ z → Region R H S w ∧ f w ≠ 0) :
    Future R H S A (Function.update f y 0) := by
  intro i hi j hj ns na link
  by_cases he : i = y
  · subst i
    obtain ⟨_,w,hw,hy,hj'⟩ := link
    by_cases hz : w = z
    · subst w
      rcases h.ends e.low e.left e.right (h.apart e.new e.old) hj' with rfl | rfl
      · exact (na e.new).elim
      · exact (ns e.old).elim
    · rcases (lit w hy hz).1 with hws | ⟨_,all⟩
      · exact (hw (h.ss hws)).elim
      · exact (ns (all _ (h.symm hj'))).elim
  · rw [Function.update_of_ne he]
    exact paint.live i hi j hj ns link

private theorem remedy (h : Scene R H S A) (e : Entry R H S A k y z)
    (paint : Painted R H S f) (r : Color) (hr : f y ≠ r) :
    ∃ b t, t ≠ r ∧ Legal R (Region R H S) b ∧ Future R H S A b ∧
      (∀ w, b w = f w ∨ b w = 0) ∧ (∀ w, w ≠ y → b w = f w) ∧ Slot R H S b y t := by
  by_cases ha : ∃ t, t ≠ r ∧ Slot R H S f y t
  · obtain ⟨t,ht,slot⟩ := ha
    exact ⟨f,t,ht,paint.legal,fun i hi j hj ns _ => paint.live i hi j hj ns,
      fun _ => .inl rfl,fun _ _ => rfl,slot⟩
  have lit := all_lit h e f r ha
  have hn := h.live_entry e paint
  refine ⟨Function.update f y 0, f y, hr, blank_legal h e paint lit, blank_live h e paint lit,
    ?_, fun _ hw => Function.update_of_ne hw _ _, hn, ?_, ?_⟩
  · intro w
    by_cases he : w = y
    · exact .inr (by rw [he, Function.update_self])
    · exact .inl (Function.update_of_ne he _ _)
  · rw [Function.update_self]
    exact hn
  · intro w hw he
    have hwy : w ≠ y := by rintro rfl; exact h.irr he
    rw [Function.update_of_ne hwy]
    exact paint.legal.edge (.inl e.old) hw he

private theorem repair (h : Scene R H S A) (paint : Painted R H S f)
    (bk : Book R H S A A f p q) (hk : k ∈ A) (same : ∀ x ∈ A, q x = q k) :
    ∃ b t, t ≠ q k ∧ Guard R H S A b p (Function.update q k t) ∧
      ∀ ⦃x y z⦄, Entry R H S A x y z → b y = 0 → x = k := by
  have guard := bk.guard paint
  have unique {x u y z w : V} (e : Entry R H S A x y z) (e' : Entry R H S A u y w) : x = u := by
    by_contra he
    exact guard.diff e e' he ((same _ e.new).trans (same _ e'.new).symm)
  by_cases ha : ∃ y z, Entry R H S A k y z
  · obtain ⟨y,z,e⟩ := ha
    have eq := (bk.face hk e).1
    have hr : f y ≠ q k := eq ▸ (bk.pos _ hk).2.2
    obtain ⟨b,t,ht,legal,live,hb,away,slot⟩ := remedy h e paint (q k) hr
    refine ⟨b,t,ht,⟨legal,live,?_,?_⟩,?_⟩
    · intro i j w ew
      constructor
      · rcases hb j with hj | hj
        · exact .inl ((bk.face ew.new ew).1.trans hj.symm)
        · exact .inr hj
      · by_cases he : i = k
        · subst i
          rw [Function.update_self, ← (h.unique e ew).1]
          exact slot
        · have hjy : j ≠ y := by
            rintro rfl
            exact he (unique ew e)
          rw [Function.update_of_ne he]
          obtain ⟨hn,h₁,h₂⟩ := (guard.face ew).2
          refine ⟨hn,by rw [away _ hjy]; exact h₁,?_⟩
          intro v hv ev
          rcases hb v with hv' | hv'
          · rw [hv']
            exact h₂ v hv ev
          · rw [hv']
            exact hn
    · intro x u i w v ew ev hxu
      exact (hxu (unique ew ev)).elim
    · intro i j w ew hz
      have hj : j = y := by
        by_contra he
        exact h.live_entry ew paint ((away _ he).symm.trans hz)
      subst j
      exact unique ew e
  · refine ⟨f,0,(bk.pos _ hk).2.1.symm,⟨guard.legal,guard.live,?_,?_⟩,?_⟩
    · intro x y z e
      have hx : x ≠ k := by rintro rfl; exact ha ⟨y,z,e⟩
      rw [Function.update_of_ne hx]
      exact guard.face e
    · intro x u i w v ew ev hxu
      exact (hxu (unique ew ev)).elim
    · intro i j w ew hz
      exact (h.live_entry ew paint hz).elim

theorem prepared (h : Scene R H S A) (paint : Painted R H S f) :
    ∃ b p q c, Guard R H S A b p q ∧ Pattern R A p q c ∧
      ∀ ⦃x y z⦄, Entry R H S A x y z → b y = 0 → c x = 0 := by
  obtain ⟨p,q,bk⟩ := reserve h paint A
  rcases pattern_or_patch h.circle bk.pos with ⟨c,hc⟩ | ⟨k,hk,same,patch⟩
  · refine ⟨f,p,q,c,bk.guard paint,hc,?_⟩
    intro x y z e hz
    exact (h.live_entry e paint hz).elim
  · obtain ⟨b,t,ht,guard,hzero⟩ := repair h paint bk hk same
    obtain ⟨c,hc,ck⟩ := patch t ht
    refine ⟨b,p,Function.update q k t,c,guard,hc,?_⟩
    intro x y z e hy
    rw [hzero e hy, ck]

end Four.Extension

/-! First add just the high vertices of the circle. -/
namespace Four.Extension

variable {V : Type} {R : V → V → Prop} {H S A : Finset V}
  {b c p q : V → Color} {x y z : V}

def Prior (R : V → V → Prop) (H S A : Finset V) (x : V) :=
  Region R H S x ∨ x ∈ A

def Arm (R : V → V → Prop) (H A : Finset V) (z : V) :=
  z ∉ H ∧ ∃ x ∈ A, R x z

structure Plan (R : V → V → Prop) (H S A : Finset V) (b p q c : V → Color) : Prop where
  scene : Scene R H S A
  guard : Guard R H S A b p q
  pat : Pattern R A p q c
  zero : ∀ ⦃x y z⦄, Entry R H S A x y z → b y = 0 → c x = 0

namespace Scene
variable (h : Scene R H S A)
include h

theorem old_not (hy : Region R H S y) : y ∉ A := by
  intro ha
  rcases hy with hs | ⟨hl,_⟩
  · exact h.fresh ha hs
  · exact hl (h.asub ha)

theorem split (hy : Region R H S y) (hx : x ∈ A) : ¬R x y := by
  rcases hy with hs | ⟨_,hl⟩
  · exact h.gap hx hs
  · exact fun hr => h.fresh hx (hl x (h.symm hr))

theorem between (hx : x ∈ A) (hy : Region R H S y) (ex : R x z) (ey : R y z) :
    Entry R H S A x y z := by
  have hz : z ∉ H := fun hh => h.split hy (h.ac x hx z hh ex) (h.symm ey)
  have hs : y ∈ S := hy.resolve_right (fun l => l.1 (h.low_high hz ey))
  exact ⟨hx,hs,hz,ex,ey⟩

theorem old_at (hy : y ∈ S) (hz : Prior R H S A z) (hr : R y z) :
    Region R H S z :=
  hz.resolve_right (fun ha => h.gap ha hy (h.symm hr))

theorem new_at (hx : x ∈ A) (hz : Prior R H S A z) (hr : R x z) : z ∈ A :=
  hz.resolve_left (fun h' => h.split h' hx hr)

theorem separate (hz : Arm R H A z) : ¬Prior R H S A z := by
  obtain ⟨hl,x,hx,ex⟩ := hz
  exact fun hu => hl (h.asub (h.new_at hx hu ex))

theorem arm_other (hz : Arm R H A z) (ey : R y z) (hy : y ∉ A) :
    ∃ x, Entry R H S A x y z := by
  obtain ⟨hl,x,hx,ex⟩ := hz
  have hxy : x ≠ y := by rintro rfl; exact hy hx
  have he := h.entry_kind hx hl ex (h.low_high hl ey) ey hxy
  exact ⟨x,he.resolve_right (fun e => hy e.1)⟩

end Scene

variable [DecidableEq V]

def overlay (A : Finset V) (b c : V → Color) (v : V) := if v ∈ A then c v else b v

theorem on_new (hx : x ∈ A) : overlay A b c x = c x := ite_eq_left hx

theorem on_old (h : Scene R H S A) (hx : Region R H S x) : overlay A b c x = b x :=
  ite_eq_right (h.old_not hx)

theorem split_region (h : Scene R H S A) (hz : Region R H (S ∪ A) z) : Prior R H S A z ∨ Arm R H A z := by
  rcases hz with hs | ⟨hl,hh⟩
  · rcases Finset.mem_union.mp hs with h | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inr h)
  · by_cases he : ∃ x ∈ A, R z x
    · obtain ⟨x,hx,he⟩ := he
      exact .inr ⟨hl,x,hx,h.symm he⟩
    · refine .inl (.inl (.inr ⟨hl,?_⟩))
      intro x hx
      exact (Finset.mem_union.mp (hh x hx)).resolve_right (fun ha => he ⟨x,ha,hx⟩)

namespace Plan
variable (d : Plan R H S A b p q c)
include d

omit [DecidableEq V] in
theorem cross (e : Entry R H S A x y z) (hx : c x ≠ 0) : c x ≠ b y := by
  rcases (d.guard.face e).1 with he | he
  · rw [← he]
    exact d.pat.miss x e.new
  · rw [he]
    exact hx

omit [DecidableEq V] in
private theorem both (hx : x ∈ A) (hy : y ∈ A) (ex : R x z) (ey : R y z)
    (hn : c x ≠ 0) (he : c x = c y) : x = y := by
  by_cases hz : z ∈ H
  · exact d.pat.pair x hx y hy z (d.scene.ac x hx z hz ex) ex ey hn he
  · by_contra hne
    have hr := d.scene.inside x hx y (d.scene.asub hy) (d.scene.fresh hy)
      ⟨hne,z,hz,ex,ey⟩
    exact d.pat.edge x hx y hy hr he

theorem legal : Legal R (Prior R H S A) (overlay A b c) := by
  have h := d.scene
  constructor
  · intro i j hi hj hr
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · rw [on_old h hi, on_old h hj]
      exact d.guard.legal.edge hi hj hr
    · exact (h.split hi hj (h.symm hr)).elim
    · exact (h.split hj hi hr).elim
    · rw [on_new hi, on_new hj]
      exact d.pat.edge i hi j hj hr
  · intro i j k hi hj ei ej hn he
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · rw [on_old h hi] at hn he
      rw [on_old h hj] at he
      exact d.guard.legal.pair hi hj ei ej hn he
    · rw [on_old h hi] at hn he
      rw [on_new hj] at he
      exact (d.cross (h.between hj hi ej ei) (he ▸ hn) he.symm).elim
    · rw [on_new hi] at hn he
      rw [on_old h hj] at he
      exact (d.cross (h.between hi hj ei ej) hn he).elim
    · rw [on_new hi] at hn he
      rw [on_new hj] at he
      exact d.both hi hj ei ej hn he

theorem live (hx : x ∈ S ∪ A) (hy : y ∈ H) (hs : y ∉ S ∪ A) (link : Link R H x y) :
    overlay A b c x ≠ 0 := by
  have ns : y ∉ S := fun h => hs (Finset.mem_union_left _ h)
  have na : y ∉ A := fun h => hs (Finset.mem_union_right _ h)
  rcases Finset.mem_union.mp hx with hx | hx
  · rw [on_old d.scene (.inl hx)]
    exact d.guard.live x hx y hy ns na link
  · have he := d.scene.inside x hx y hy ns link
    exact (na (d.scene.ac x hx y hy he)).elim

end Plan
end Four.Extension

/-! Give each new low vertex a color compatible with all existing vertices. -/
namespace Four.Extension

variable {V : Type} {R : V → V → Prop} {H S A : Finset V}
  {b c p q f : V → Color} {x y z : V}

structure Safe (R : V → V → Prop) (H S A : Finset V)
    (f q : V → Color) (z : V) (d : Color) : Prop where
  edge : ∀ x, R x z → d ≠ f x
  pair : ∀ x u, R x z → Prior R H S A u → R x u → d ≠ 0 → d ≠ f u
  used : ∀ ⦃x y⦄, Entry R H S A x y z → d ≠ 0 → d = q x

private theorem zero_safe (h : Scene R H S A) (hz : z ∉ H) (ex : R x z) (ey : R y z)
    (hne : x ≠ y) (hx : f x ≠ 0) (hy : f y ≠ 0) :
    Safe R H S A f q z 0 := by
  constructor
  · intro w ew
    rcases h.ends hz ex ey hne ew with rfl | rfl
    · exact hx.symm
    · exact hy.symm
  · exact fun _ _ _ _ _ hn => (hn rfl).elim
  · intro i j _ hn
    exact (hn rfl).elim

private theorem extra_neighbor (h : Scene R H S A) (hx : x ∈ H) (hz : z ∉ H)
    (hy : y ∈ H) (ex : R x z) (e : R x y) :
    ∃ u, ∀ t, R x t → t ≠ z → t = y ∨ t = u := by
  obtain ⟨u,v,_,_,_,_,_,other⟩ := h.other hx ex
  have hne : y ≠ z := by rintro rfl; contradiction
  rcases (other y e).resolve_left hne with rfl | rfl
  · exact ⟨v,fun t ht he => (other t ht).resolve_left he⟩
  · exact ⟨u,fun t ht he => ((other t ht).resolve_left he).symm⟩

/-- A low vertex on a doubled edge in the circle sees at most three
different nonzero colors when one end of the edge is zero. -/
private theorem parallel_safe (h : Scene R H S A)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∉ H) (ex : R x z) (ey : R y z)
    (hne : x ≠ y) (e : R x y) (h0 : f x = 0) :
    ∃ d, Safe R H S A f q z d := by
  obtain ⟨u,hu⟩ := extra_neighbor h (h.asub hx) hz (h.asub hy) ex e
  obtain ⟨v,hv⟩ := extra_neighbor h (h.asub hy) hz (h.asub hx) ey (h.symm e)
  obtain ⟨d,hd,hdy,hdu,hdv⟩ := RingProof.avoid (f y) (f u) (f v)
  have hdx : d ≠ f x := h0.symm ▸ hd
  refine ⟨d,?_⟩
  constructor
  · intro w ew
    rcases h.ends hz ex ey hne ew with rfl | rfl <;> assumption
  · intro w t ew ht et _
    have htz : t ≠ z := by
      rintro rfl
      exact h.separate ⟨hz,x,hx,ex⟩ ht
    rcases h.ends hz ex ey hne ew with rfl | rfl
    · rcases hu t et htz with rfl | rfl <;> assumption
    · rcases hv t et htz with rfl | rfl <;> assumption
  · intro i j ej _
    rcases h.ends hz ex ey hne ej.right with rfl | rfl
    · exact (h.fresh hx ej.old).elim
    · exact (h.fresh hy ej.old).elim

variable [DecidableEq V]

namespace Plan
variable (d : Plan R H S A b p q c)
include d

private theorem use_slot (e : Entry R H S A x y z) (hc : c x = 0) :
    Safe R H S A (overlay A b c) q z (q x) := by
  have h := d.scene
  obtain ⟨hn,hf,avoid⟩ := (d.guard.face e).2
  constructor
  · intro i hi
    rcases h.ends e.low e.left e.right (h.apart e.new e.old) hi with rfl | rfl
    · rw [on_new e.new,hc]
      exact hn
    · rw [on_old h (.inl e.old)]
      exact hf
  · intro i j hi hj hr _
    rcases h.ends e.low e.left e.right (h.apart e.new e.old) hi with rfl | rfl
    · have hj' := h.new_at e.new hj hr
      rw [on_new hj']
      exact (d.pat.side _ e.new _ hj' hr hc).symm
    · have hj' := h.old_at e.old hj hr
      rw [on_old h hj']
      exact avoid j hj' hr
  · intro i j e' _
    have he := h.ends e.low e.left e.right (h.apart e.new e.old) e'.left
    exact congrArg q ((he.resolve_right (h.apart e'.new e.old)).symm)

theorem supply (hz : Arm R H A z) : ∃ t, Safe R H S A (overlay A b c) q z t := by
  have h := d.scene
  obtain ⟨hl,x,hx,ex⟩ := hz
  obtain ⟨y,hy,hne,ey⟩ := h.twin hl ex
  rcases h.entry_kind hx hl ex hy ey hne with e | ⟨ha,ea⟩
  · by_cases hc : c x = 0
    · exact ⟨q x, d.use_slot e hc⟩
    · exact ⟨0,zero_safe h hl ex ey hne (by rw [on_new hx]; exact hc)
        (by rw [on_old h (.inl e.old)]; exact fun he => hc (d.zero e he))⟩
  · by_cases hc : c x = 0
    · exact parallel_safe h hx ha hl ex ey hne ea (by rw [on_new hx,hc])
    · by_cases hc' : c y = 0
      · exact parallel_safe h ha hx hl ey ex hne.symm (h.symm ea) (by rw [on_new ha,hc'])
      · exact ⟨0,zero_safe h hl ex ey hne (by rw [on_new hx]; exact hc)
          (by rw [on_new ha]; exact hc')⟩

theorem separate_arms {u v w : V} {a a' : Color} (hu : Arm R H A u) (hv : Arm R H A v)
    (su : Safe R H S A (overlay A b c) q u a)
    (sv : Safe R H S A (overlay A b c) q v a')
    (eu : R w u) (ev : R w v) (hn : a ≠ 0) (he : a = a') : u = v := by
  have h := d.scene
  by_cases hw : w ∈ A
  · exact h.single hw hu.1 hv.1 eu ev
  · obtain ⟨i,ei⟩ := h.arm_other hu eu hw
    obtain ⟨j,ej⟩ := h.arm_other hv ev hw
    by_cases hij : i = j
    · subst j
      exact (h.unique ei ej).2
    · have hai := su.used ei hn
      have haj := sv.used ej (he ▸ hn)
      exact (d.guard.diff ei ej hij (hai.symm.trans (he.trans haj))).elim

end Plan
end Four.Extension

/-! Add a closed circle whose remaining arms are parallel to its edges. -/
namespace Four
namespace Extension
variable {V : Type} [DecidableEq V] {R : V → V → Prop}
  {H S A : Finset V} {b c p q : V → Color}

theorem Plan.finish (d : Plan R H S A b p q c) :
    ∃ g, Painted R H (S ∪ A) g := by
  classical
  have h := d.scene
  have sel : ∀ z, ∃ a, Arm R H A z → Safe R H S A (overlay A b c) q z a := by
    intro z
    by_cases hz : Arm R H A z
    · obtain ⟨a,ha⟩ := d.supply hz
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun he => (hz he).elim⟩
  choose a ha using sel
  let g (z : V) := if Arm R H A z then a z else overlay A b c z
  have old {z : V} (hz : Prior R H S A z) : g z = overlay A b c z :=
    ite_eq_right (fun e => h.separate e hz)
  have safe {z : V} (hz : Arm R H A z) : Safe R H S A (overlay A b c) q z (g z) := by
    have eq : g z = a z := ite_eq_left hz
    rw [eq]
    exact ha z hz
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro i j hi hj e
    rcases split_region h hi with hi | hi <;> rcases split_region h hj with hj | hj
    · rw [old hi,old hj]
      exact d.legal.edge hi hj e
    · rw [old hi]
      exact ((safe hj).edge i e).symm
    · rw [old hj]
      exact (safe hi).edge j (h.symm e)
    · exact (hi.1 (h.low_high hj.1 e)).elim
  · intro i j w hi hj ei ej hn eq
    rcases split_region h hi with hi | hi <;> rcases split_region h hj with hj | hj
    · rw [old hi] at hn eq
      rw [old hj] at eq
      exact d.legal.pair hi hj ei ej hn eq
    · have hn' : g j ≠ 0 := eq ▸ hn
      rw [old hi] at eq
      exact ((safe hj).pair w i (h.symm ej) hi (h.symm ei) hn' eq.symm).elim
    · rw [old hj] at eq
      exact ((safe hi).pair w j (h.symm ei) hj (h.symm ej) hn eq).elim
    · exact d.separate_arms hi hj (safe hi) (safe hj) (h.symm ei) (h.symm ej) hn eq
  · intro i hi j hj hn link
    have prior : Prior R H S A i :=
      (Finset.mem_union.mp hi).imp_left (fun hs => .inl hs)
    rw [old prior]
    exact d.live hi hj hn link

end Extension

open Extension in
theorem extend {V : Type} [Fintype V] [DecidableEq V] {R : V → V → Prop}
    [DecidableRel R] {H S A : Finset V} {f : V → Color}
    (core : Core R H) (ss : S ⊆ H) (sc : Closed R H S)
    (asub : A ⊆ H) (ac : Closed R H A) (dis : Disjoint A S) (circle : Circle R A)
    (inside : ∀ x ∈ A, ∀ y ∈ H, y ∉ S → Link R H x y → R x y)
    (paint : Painted R H S f) : ∃ g, Painted R H (S ∪ A) g := by
  have h : Scene R H S A := ⟨core,ss,sc,asub,ac,dis,circle,inside⟩
  obtain ⟨b,p,q,c,guard,pat,zero⟩ := prepared h paint
  exact Plan.finish ⟨h,guard,pat,zero⟩

end Four
