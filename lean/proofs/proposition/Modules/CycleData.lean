import Structure
import Lists

/-! Transferring the list coloring result to a circle of vertices. -/
namespace Four.Extension
variable {V : Type} {R : V → V → Prop} {A : Finset V}
  {p q c : V → Color} {n : ℕ} [NeZero n]

private theorem next_iff (hn : 3 ≤ n) (i j : Fin n) :
    j = i+1 ↔ i.val+1 = j.val ∨ (j.val = 0 ∧ i.val+1 = n) := by
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
  by_cases he : i.val + 1 = n
  · rw [he, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (show i.val + 1 < n by omega)]
    omega

private theorem cyclic (hn : 3 ≤ n) (i j : Fin n) :
    Around i j ↔ j = i+1 ∨ j = i-1 := by
  rw [eq_sub_iff_add_eq, eq_comm (a := j+1), next_iff hn, next_iff hn]
  unfold Around
  tauto

theorem circle_neighbors (h : Circle R A) {x : V} (hx : x ∈ A) :
    ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ R x u ∧ R x v := by
  obtain ⟨m, hm, v, vi, vm, vr⟩ := h
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨i,rfl⟩ := (vm x).mp hx
  refine ⟨v (i+1), (vm _).mpr ⟨_,rfl⟩, v (i-1), (vm _).mpr ⟨_,rfl⟩,
    fun h => ?_, (vr ..).mpr ((cyclic hm ..).mpr (.inl rfl)),
    (vr ..).mpr ((cyclic hm ..).mpr (.inr rfl))⟩
  have e := eq_sub_iff_add_eq.mp (vi h)
  rw [add_assoc] at e
  have e' : (1 : Fin m) + 1 = 0 := add_left_cancel (e.trans (add_zero i).symm)
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega),
    Nat.mod_eq_of_lt (show 1+1 < m by omega), Fin.val_zero] at e'
  omega

structure Pattern (R : V → V → Prop) (A : Finset V) (p q c : V → Color) : Prop where
  miss : ∀ x ∈ A, c x ≠ p x
  edge : ∀ x ∈ A, ∀ y ∈ A, R x y → c x ≠ c y
  pair : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x z → R y z → c x ≠ 0 → c x = c y → x = y
  side : ∀ x ∈ A, ∀ y ∈ A, R x y → c x = 0 → c y ≠ q x

private theorem lift_pattern (hn : 3 ≤ n) {v : Fin n → V}
    (vm : ∀ x, x ∈ A ↔ ∃ i, v i = x) (vr : ∀ i j, R (v i) (v j) ↔ Around i j)
    (miss : ∀ i, c (v i) ≠ p (v i))
    (edge : ∀ i, c (v i) ≠ c (v (i+1)))
    (far : ∀ i, c (v i) ≠ 0 → c (v i) ≠ c (v (i+1+1)))
    (side : ∀ i, c (v i) = 0 → c (v (i+1)) ≠ q (v i) ∧ c (v (i-1)) ≠ q (v i)) :
    Pattern R A p q c := by
  constructor
  · intro x hx
    obtain ⟨i,rfl⟩ := (vm x).mp hx
    exact miss i
  · intro x hx y hy hxy
    obtain ⟨i,rfl⟩ := (vm x).mp hx
    obtain ⟨j,rfl⟩ := (vm y).mp hy
    rcases (cyclic hn ..).mp ((vr ..).mp hxy) with h | h
    · exact h.symm ▸ edge i
    · have h' := eq_sub_iff_add_eq.mp h
      exact h' ▸ (edge j).symm
  · intro x hx y hy z hz hxz hyz hnz he
    obtain ⟨i,rfl⟩ := (vm x).mp hx
    obtain ⟨j,rfl⟩ := (vm y).mp hy
    obtain ⟨k,rfl⟩ := (vm z).mp hz
    rcases (cyclic hn ..).mp ((vr ..).mp hxz) with hk | hk <;>
      rcases (cyclic hn ..).mp ((vr ..).mp hyz) with hl | hl
    · exact congrArg v (add_right_cancel (hk.symm.trans hl))
    · have e := eq_sub_iff_add_eq.mp (hk.symm.trans hl)
      exact (far i hnz (e.symm ▸ he)).elim
    · have e := eq_sub_iff_add_eq.mp (hl.symm.trans hk)
      exact (far j (he ▸ hnz) (e.symm ▸ he.symm)).elim
    · exact congrArg v (sub_left_inj.mp (hk.symm.trans hl))
  · intro x hx y hy hxy he
    obtain ⟨i,rfl⟩ := (vm x).mp hx
    obtain ⟨j,rfl⟩ := (vm y).mp hy
    rcases (cyclic hn ..).mp ((vr ..).mp hxy) with rfl | rfl
    · exact (side _ he).1
    · exact (side _ he).2

private theorem lift_goal (hn : 3 ≤ n) {v : Fin n → V} (vi : Function.Injective v)
    (vm : ∀ x, x ∈ A ↔ ∃ i, v i = x) (vr : ∀ i j, R (v i) (v j) ↔ Around i j)
    (h : RingProof.Goal (fun i => p (v i)) (fun i => q (v i))) :
    ∃ c, Pattern R A p q c := by
  obtain ⟨d,hm,he,hf,hz⟩ := h
  refine ⟨Function.extend v d p, lift_pattern hn vm vr ?_ ?_ ?_ ?_⟩
  · simpa only [vi.extend_apply] using hm
  · simpa only [vi.extend_apply] using he
  · simpa only [vi.extend_apply] using hf
  · simpa only [vi.extend_apply] using hz

private theorem exceptional (a b t : Color) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (ht : t ≠ b) :
    ∃ d : Fin 5 → Color, d 0 = 0 ∧ (∀ i, d i ≠ a) ∧ (∀ i, d i ≠ d (i+1)) ∧
      (∀ i, d i ≠ 0 → d i ≠ d (i+1+1)) ∧
      (∀ i, d i = 0 → d (i+1) ≠ (if i = 0 then t else b) ∧
        d (i-1) ≠ (if i = 0 then t else b)) := by
  obtain ⟨u,hu,hua,hub,hut⟩ := RingProof.avoid a b t
  obtain ⟨w,hw,hwa,hwb,hwu⟩ := RingProof.avoid a b u
  let d (i : Fin 5) := if i = 1 then u else if i = 3 then w else if i = 4 then b else 0
  refine ⟨d, rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha.symm
    · exact hua
    · exact ha.symm
    · exact hwa
    · exact hab.symm
  · intro i
    fin_cases i
    · exact hu.symm
    · exact hu
    · exact hw.symm
    · exact hwb
    · exact hb
  · intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact hwu.symm
    · exact (hi rfl).elim
    · exact hw
    · exact hub.symm
  · intro i hi
    fin_cases i
    · exact ⟨hut,ht.symm⟩
    · exact (hu hi).elim
    · exact ⟨hwb,hub⟩
    · exact (hw hi).elim
    · exact (hb hi).elim

variable [DecidableEq V]

theorem pattern_or_patch (circle : Circle R A)
    (h : ∀ x ∈ A, p x ≠ 0 ∧ q x ≠ 0 ∧ p x ≠ q x) :
    (∃ c, Pattern R A p q c) ∨
    (∃ k ∈ A, (∀ x ∈ A, q x = q k) ∧
      ∀ t : Color, t ≠ q k → ∃ c, Pattern R A p (Function.update q k t) c ∧ c k = 0) := by
  obtain ⟨m,hm,v,vi,vm,vr⟩ := circle
  let _ : NeZero m := ⟨by omega⟩
  have va (i : Fin m) : v i ∈ A := (vm _).mpr ⟨_,rfl⟩
  by_cases he : m = 5 ∧ ∀ i j, p (v i) = p (v j) ∧ q (v i) = q (v j)
  · obtain ⟨rfl, he⟩ := he
    refine .inr ⟨v 0, va 0, ?_, ?_⟩
    · intro x hx
      obtain ⟨i,rfl⟩ := (vm x).mp hx
      exact (he i 0).2
    · intro t ht
      obtain ⟨ha,hb,hab⟩ := h _ (va 0)
      obtain ⟨d,d0,dm,de,df,ds⟩ := exceptional _ _ t ha hb hab ht
      refine ⟨Function.extend v d p, lift_pattern hm vm vr ?_ ?_ ?_ ?_, ?_⟩
      · intro i
        rw [vi.extend_apply, (he i 0).1]
        exact dm i
      · simpa only [vi.extend_apply] using de
      · simpa only [vi.extend_apply] using df
      · intro i hi
        rw [vi.extend_apply] at hi
        rw [vi.extend_apply, vi.extend_apply]
        have eq : Function.update q (v 0) t (v i) = if i = 0 then t else q (v 0) := by
          by_cases ei : i = 0
          · simp [ei]
          · rw [Function.update_of_ne (vi.ne ei), ite_eq_right_iff.mpr (fun h' => (ei h').elim),
              (he i 0).2]
        rw [eq]
        exact ds i hi
      · rw [vi.extend_apply, d0]
  · refine .inl (lift_goal hm vi vm vr ?_)
    exact Four.ring hm (fun i => p (v i)) (fun i => q (v i))
      (fun i => (h _ (va i)).1) (fun i => (h _ (va i)).2.1)
      (fun i => (h _ (va i)).2.2) (fun h₅ eq => he ⟨h₅,eq⟩)

end Four.Extension

/-! Geometry of the arms entering one uncolored circle. -/
namespace Four.Extension

variable {V : Type} {R : V → V → Prop} {H S A : Finset V} {x y z u v w : V}

structure Scene (R : V → V → Prop) (H S A : Finset V) : Prop extends Core R H where
  ss : S ⊆ H
  sc : Closed R H S
  asub : A ⊆ H
  ac : Closed R H A
  dis : Disjoint A S
  circle : Circle R A
  inside : ∀ x ∈ A, ∀ y ∈ H, y ∉ S → Link R H x y → R x y

structure Entry (R : V → V → Prop) (H S A : Finset V) (x y z : V) : Prop where
  new : x ∈ A
  old : y ∈ S
  low : z ∉ H
  left : R x z
  right : R y z

namespace Scene
variable (h : Scene R H S A)
include h

theorem fresh (hx : x ∈ A) : x ∉ S := Finset.disjoint_left.mp h.dis hx

theorem apart (hx : x ∈ A) (hy : y ∈ S) : x ≠ y := by
  rintro rfl
  exact h.fresh hx hy

theorem gap (hx : x ∈ A) (hy : y ∈ S) : ¬ R x y := by
  intro e
  exact h.fresh (h.ac x hx y (h.ss hy) e) hy

theorem other (hx : x ∈ H) (hz : R x z) :
    ∃ u v, u ≠ v ∧ u ≠ z ∧ v ≠ z ∧ R x u ∧ R x v ∧
      ∀ t, R x t → t = z ∨ t = u ∨ t = v := by
  obtain ⟨a,b,c,hab,hac,hbc,had⟩ := h.high x hx
  rcases (had _).mp hz with rfl | rfl | rfl
  · exact ⟨b,c,hbc,hab.symm,hac.symm,(had _).mpr (.inr (.inl rfl)),
      (had _).mpr (.inr (.inr rfl)),fun t => (had t).mp⟩
  · refine ⟨a,c,hac,hab,hbc.symm,(had _).mpr (.inl rfl),
      (had _).mpr (.inr (.inr rfl)),?_⟩
    intro t ht
    have := (had _).mp ht
    tauto
  · refine ⟨a,b,hab,hac,hbc,(had _).mpr (.inl rfl),
      (had _).mpr (.inr (.inl rfl)),?_⟩
    intro t ht
    have := (had _).mp ht
    tauto

theorem single (hx : x ∈ A) (hz : z ∉ H) (hw : w ∉ H)
    (ex : R x z) (ex' : R x w) : z = w := by
  obtain ⟨a,ha,b,hb,hab,ea,eb⟩ := circle_neighbors h.circle hx
  have ha' := h.asub ha
  have hb' := h.asub hb
  obtain ⟨u,v,huv,_,_,_,_,other⟩ := h.other (h.asub hx) ex
  have h₁ := other _ ea
  have h₂ := other _ eb
  have h₃ := other _ ex'
  grind

theorem low_high (hz : z ∉ H) (ex : R x z) : x ∈ H := by
  obtain ⟨a,ha,b,hb,_,had⟩ := h.low z hz
  rcases (had _).mp (h.symm ex) with rfl | rfl <;> assumption

theorem ends (hz : z ∉ H) (ex : R x z) (ey : R y z) (hne : x ≠ y)
    (ew : R w z) : w = x ∨ w = y := by
  obtain ⟨a,_,b,_,_,had⟩ := h.low z hz
  have h₁ := (had _).mp (h.symm ex)
  have h₂ := (had _).mp (h.symm ey)
  have h₃ := (had _).mp (h.symm ew)
  grind

theorem twin (hz : z ∉ H) (ex : R x z) :
    ∃ y ∈ H, x ≠ y ∧ R y z := by
  obtain ⟨a,ha,b,hb,hab,had⟩ := h.low z hz
  rcases (had _).mp (h.symm ex) with rfl | rfl
  · exact ⟨b,hb,hab,h.symm ((had _).mpr (.inr rfl))⟩
  · exact ⟨a,ha,hab.symm,h.symm ((had _).mpr (.inl rfl))⟩

theorem unique (e : Entry R H S A x y z) (e' : Entry R H S A x v w) :
    y = v ∧ z = w := by
  have he := h.single e.new e.low e'.low e.left e'.left
  subst w
  have hev := h.ends e.low e.left e.right (h.apart e.new e.old) e'.right
  exact ⟨((hev.resolve_left (h.apart e.new e'.old).symm)).symm,rfl⟩

theorem same (e : Entry R H S A x y z) (e' : Entry R H S A u y z) : x = u := by
  have hu := h.ends e.low e.left e.right (h.apart e.new e.old) e'.left
  exact (hu.resolve_right (h.apart e'.new e.old)).symm

theorem uncovered (hx : x ∈ A) (hz : z ∉ H) (ex : R x z) : ¬Region R H S z := by
  rintro (hs | ⟨_,hs⟩)
  · exact hz (h.ss hs)
  · exact h.fresh hx (hs _ (h.symm ex))

theorem live_entry (e : Entry R H S A x y z) {f : V → Color} (paint : Painted R H S f) :
    f y ≠ 0 :=
  paint.live y e.old x (h.asub e.new) (h.fresh e.new)
    ⟨(h.apart e.new e.old).symm,z,e.low,e.right,e.left⟩

theorem entry_kind (hx : x ∈ A) (hz : z ∉ H) (ex : R x z)
    (hy : y ∈ H) (ey : R y z) (hxy : x ≠ y) :
    Entry R H S A x y z ∨ (y ∈ A ∧ R x y) := by
  by_cases hs : y ∈ S
  · exact .inl ⟨hx,hs,hz,ex,ey⟩
  · have e := h.inside x hx y hy hs ⟨hxy,z,hz,ex,ey⟩
    exact .inr ⟨h.ac x hx y hy e,e⟩

end Scene
end Four.Extension

/-! Reserve distinct colors for the new arms at each old vertex. -/
namespace Four.Extension

variable {V : Type} {R : V → V → Prop} {H S A T : Finset V}
  {f p q : V → Color} {x y z : V}

structure Book (R : V → V → Prop) (H S A T : Finset V) (f p q : V → Color) : Prop where
  pos : ∀ x ∈ T, p x ≠ 0 ∧ q x ≠ 0 ∧ p x ≠ q x
  face : ∀ ⦃x y z⦄, x ∈ T → Entry R H S A x y z →
    p x = f y ∧ ∀ t, Region R H S t → R y t → q x ≠ f t
  diff : ∀ ⦃x u y z w⦄, x ∈ T → u ∈ T →
    Entry R H S A x y z → Entry R H S A u y w → x ≠ u → q x ≠ q u

private theorem one_slot (h : Scene R H S A) (paint : Painted R H S f) (hx : x ∉ T)
    (q : V → Color) : ∃ a b : Color, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
    ∀ ⦃y z⦄, Entry R H S A x y z → a = f y ∧
      (∀ t, Region R H S t → R y t → b ≠ f t) ∧
      ∀ ⦃u w⦄, u ∈ T → Entry R H S A u y w → b ≠ q u := by
  classical
  by_cases he : ∃ y z, Entry R H S A x y z
  · obtain ⟨y,z,e⟩ := he
    have hf := h.live_entry e paint
    let taken (t : V) := ∃ u ∈ T, Entry R H S A u y t
    let color (t : V) := if ht : taken t then q ht.choose else f t
    obtain ⟨u,v,_,_,_,_,_,ho⟩ := h.other (h.ss e.old) e.right
    obtain ⟨b,hb,hbf,hbu,hbv⟩ := RingProof.avoid (f y) (color u) (color v)
    have avoid (t : V) (hr : R y t) (hne : t ≠ z) : b ≠ color t := by
      rcases (ho t hr).resolve_left hne with rfl | rfl <;> assumption
    refine ⟨f y,b,hf,hb,hbf.symm,?_⟩
    intro y' z' e'
    obtain ⟨rfl,rfl⟩ := h.unique e e'
    refine ⟨rfl,?_,?_⟩
    · intro t ht hr
      have nt : ¬taken t := by
        rintro ⟨_,_,et⟩
        exact h.uncovered et.new et.low et.left ht
      have htz : t ≠ z := by
        rintro rfl
        exact h.uncovered e.new e.low e.left ht
      simpa [color, nt] using avoid t hr htz
    · intro r w hr er
      have hw : taken w := ⟨r,hr,er⟩
      have hwz : w ≠ z := by
        rintro rfl
        exact hx ((h.same e er).symm ▸ hr)
      have eq : color w = q r := by
        dsimp [color]
        rw [dite_eq_left hw]
        exact congrArg q (h.same hw.choose_spec.2 er)
      simpa only [eq] using avoid w er.right hwz
  · refine ⟨1,2,by decide,by decide,by decide,?_⟩
    intro y z e
    exact (he ⟨y,z,e⟩).elim

variable [DecidableEq V]

private theorem Book.add (h : Scene R H S A) (paint : Painted R H S f)
    (bk : Book R H S A T f p q) (hx : x ∉ T) :
    ∃ p' q', Book R H S A (insert x T) f p' q' := by
  obtain ⟨a,b,ha,hb,hab,slot⟩ := one_slot h paint hx q
  have ne (t : V) (ht : t ∈ T) : t ≠ x := by rintro rfl; contradiction
  refine ⟨Function.update p x a, Function.update q x b, ?_⟩
  constructor
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simpa only [Function.update_self] using And.intro ha (And.intro hb hab)
    · rw [Function.update_of_ne (ne _ ht), Function.update_of_ne (ne _ ht)]
      exact bk.pos t ht
  · intro t y z ht e
    rcases Finset.mem_insert.mp ht with rfl | ht
    · rw [Function.update_self, Function.update_self]
      exact ⟨(slot e).1, (slot e).2.1⟩
    · rw [Function.update_of_ne (ne _ ht), Function.update_of_ne (ne _ ht)]
      exact bk.face ht e
  · intro t r y z w ht0 hr e e' htr
    rcases Finset.mem_insert.mp ht0 with rfl | ht
    · have hrt := (Finset.mem_insert.mp hr).resolve_left htr.symm
      rw [Function.update_self, Function.update_of_ne htr.symm]
      exact (slot e).2.2 hrt e'
    · rcases Finset.mem_insert.mp hr with rfl | hr
      · rw [Function.update_self, Function.update_of_ne htr]
        exact ((slot e').2.2 ht e).symm
      · rw [Function.update_of_ne (ne _ ht), Function.update_of_ne (ne _ hr)]
        exact bk.diff ht hr e e' htr

theorem reserve (h : Scene R H S A) (paint : Painted R H S f) (T : Finset V) :
    ∃ p q, Book R H S A T f p q := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨f,f,?_⟩
    constructor <;> simp
  | @insert x T hx ih =>
    obtain ⟨p,q,bk⟩ := ih
    exact bk.add h paint hx

end Four.Extension
