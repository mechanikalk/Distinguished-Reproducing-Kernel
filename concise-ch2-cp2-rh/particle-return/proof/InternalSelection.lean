import InternalProjection

set_option autoImplicit false
set_option genInjectivity false

-- RHAxisReadSelection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Recover the short criterion from the selected graphs. This
    direction does not take the original input proof as an argument. -/
theorem axisread_fold (s : rax_solution Q e K L) (ee : Q e e) :
    hs_member K L (((∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ∧
      (∀ x y, Q x y ↔ Links L x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ K x y a) ∧ (∀ x y b, V x y b ↔ L x y b)) ∧
      (∀ Z, Z ↔ hs_member K L Z)) := by
  have input := axisread_criterion.mp ⟨e,K,L,ee,s⟩
  exact (hs_member_rule s _).mp ⟨input,unitrow_readback s ee,hs_exact_repeat s,hs_member_rule s⟩


/-- The output equation a = b(1+z)^3 selects both graphs at every
    recovered unit. The third power is fixed up to the contact row. -/
theorem axisread_select (h : (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ∧
      (∀ x y, Q x y ↔ Links B x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links C) ∨ Equivalent R (Links B)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ C x y a) ∧ (∀ x y b, V x y b ↔ B x y b)) ∧
      (∀ Z, Z ↔ hs_member C B Z)) := by
  obtain ⟨mark,all⟩ := unitrow_select ⟨h.1,axisread_extract h.2⟩
  refine ⟨mark,?_⟩
  intro e ee add mul S C B
  obtain ⟨graphs,links,powers,_⟩ := all e ee
  exact ⟨graphs,links,powers,axisread_fold graphs.1 ee⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHOpposed
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q H G A B P R : X → X → Prop}
variable {e f i j k t u v w x y z a b c d : X}

/-- One forward motion on the left and the partner read backwards
    on the right give two consecutive forward motions. -/
theorem opposed_twice (p : Contact.Paired Q H G) :
    (∀ u v, H i u → G v j → Q u v) ↔ (∀ u v, H i u → H u v → Q v j) := by
  constructor
  · intro back u v iu uv
    obtain ⟨w,wj⟩ := p.2.1.2.1 j
    exact (p.2.2 uv wj).mp (back u w iu wj)
  intro twice u v iu vj
  obtain ⟨w,uw⟩ := p.1.1 u
  exact (p.2.2 uw vj).mpr (twice u w iu uw)


/-- Separate horizontal return from the directional reading.
    A returned name can differ from the starting name. -/
theorem opposed_split (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    (∀ x y, Q x y → Q y x) ∧
    (∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ∧
    ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j := by
  let W := fun z x => (∀ t, Contact.A Q z t → ¬ Q x t) ∨
        ∃ H G, Contact.Paired Q H G ∧
          ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v
  have back : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧ PairLink Q x k d o ∧
      PairLink Q d o x z ∧ Q t z ∧ W z x := by
    intro x k t
    apply (h x k t).trans
    constructor
    · rintro ⟨o,d,z,zero,l,r,tz,test⟩
      exact ⟨o,d,z,zero,l,r,tz,test.imp_left (fun a y zy xy => zero y ((a y zy).mp xy))⟩
    rintro ⟨o,d,z,zero,l,r,tz,test⟩
    exact ⟨o,d,z,zero,l,r,tz,test.imp_left (fun a y zy =>
      ⟨fun xy => (a y zy xy).elim,fun oy => (zero y oy).elim⟩)⟩
  obtain ⟨sym,ret⟩ := unitrow_reverse_iff.mp (axisread_reverse back)
  refine ⟨sym,ret,?_⟩
  intro k x kk
  obtain ⟨z,kz,_,test⟩ := axisread_probe back kk x
  rcases test with quiet|⟨H,G,p,hit⟩
  · exact .inl (fun t kt => quiet t (local_incidence (frame_direction.mpr
      (am_along (frame_direction.mp (local_incidence kt)) kz))))
  refine .inr ⟨H,G,p,?_⟩
  intro A B q i j u v ki xj iu uv
  obtain ⟨a,za⟩ := q.1.1 z
  obtain ⟨b,ab⟩ := p.1.1 a
  obtain ⟨c,bc⟩ := p.1.1 b
  have ac := contactlaw_image p (contactlaw_image p (contactlaw_image q kz ki za) iu ab) uv bc
  exact (ac j).mpr ((opposed_twice p).mp
    (fun r s ar sj => hit A B q a j r s za xj ar sj) b c ab bc)


/-- A motion which sends the reference to a contact of x can
    serve at every simultaneous image. The same witness works
    for all relabellings. -/
theorem opposed_uniform (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j) (kk : Q k k)
    (p : Contact.Paired Q H G) (kb : H k b) (bx : Q b x)
    (sym : ∀ x y, Q x y → Q y x) :
    ∃ P R, Contact.Paired Q P R ∧
    ∀ A B, Contact.Paired Q A B → ∀ i u v, A k i → A b u → P i v → Contact.Row Q u v := by
  rcases read k x kk with quiet|⟨S,T,m,hit⟩
  · exact (quiet b ((p.1.2.2 kb k).mp (.inl am_refl)) (sym _ _ bx)).elim
  have pair := repeat_paired.mpr (sc_join (repeat_paired.mp m) (repeat_paired.mp m))
  refine ⟨_,_,pair,?_⟩
  rintro A B q i u v ki bu ⟨w,iw,wv⟩
  obtain ⟨j,xj⟩ := q.2.1.1 x
  have ku := (q.1.2.2 bu k).mp ((p.1.2.2 kb k).mp (.inl am_refl))
  have uv := (m.1.2.2 wv u).mp ((m.1.2.2 iw u).mp
    ((q.1.2.2 ki u).mp (local_incidence ku)))
  exact ge_touch (frame_direction.mp uv) ((q.2.2 bu xj).mp bx) (hit A B q i j w v ki xj iw wv)


/-- Changes agreeing on the reference have equal rows at every
    point reached from the reference. -/
theorem opposed_pin (sym : ∀ x y, Q x y → Q y x) (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j)
    (kk : Q k k) (p : Contact.Paired Q H G) (kb : H k b)
    (q : Contact.Paired Q A B) (r : Contact.Paired Q P R)
    (ki : A k i) (kj : P k j) (bu : A b u) (bv : P b v) (ij : Contact.Row Q i j) :
    Contact.Row Q u v := by
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨_,_,m,all⟩ := opposed_uniform read kk p kb ((p.2.2 kb kx).mp kk) sym
  obtain ⟨a,ia⟩ := m.1.1 i
  obtain ⟨c,jc⟩ := m.1.1 j
  exact am_trans (all _ _ q _ _ _ ki bu ia)
    (am_trans (contactlaw_image m ij ia jc) (am_rev (all _ _ r _ _ _ kj bv jc)))


/-- Uniform positive contact forces the two orders to agree at k.
    The proof uses neither a prescribed group nor full cell agreement. -/
theorem opposed_exchange (sym : ∀ x y, Q x y → Q y x) (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j)
    (kk : Q k k) (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (kb : H k b) (ki : A k i) (bu : A b u) (iv : H i v) : Contact.Row Q u v := by
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨_,_,m,all⟩ := opposed_uniform read kk p kb ((p.2.2 kb kx).mp kk) sym
  obtain ⟨a,ka⟩ := m.1.1 k
  obtain ⟨c,ic⟩ := m.1.1 i
  have ba := all Eq Eq (repeat_paired.mpr (sc_refl Q)) k b a rfl rfl ka
  exact am_trans (all _ _ q _ _ _ ki bu ic)
    (opposed_pin sym read kk q ki m p ka kb ic iv (am_rev ba))


theorem opposed_preserve (sym : ∀ x y, Q x y → Q y x) (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j)
    (kk : Q k k) (p : Contact.Paired Q H G) (ki : H k i) (xj : G x j) :
    Contact.Match Q k x i j := by
  intro A B q b c kb ic
  obtain ⟨d,bd⟩ := p.1.1 b
  exact (p.2.2 bd xj).trans (opposed_exchange sym read kk p q ki kb ic bd j).symm


/-- A quiet point on the reference direction must be blank.
    First find a covering unit e with a transverse test. The
    contact at k transports that test to the direction of k. -/
theorem opposed_blank (sym : ∀ x y, Q x y → Q y x)
    (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j)
    (kk : Q k k) (kx : Contact.A Q k x)
    (quiet : ∀ t, Contact.A Q k t → ¬ Q x t) : Origin Q x := by
  obtain ⟨e,f,i,ee,ek,fi,off⟩ := unitrow_cover ret kk
  obtain ⟨o,_,zero,_⟩ := (recenter_split.mp ret).1 k k k kk
  rcases read e k ee with miss|⟨H,G,p,hit⟩
  · exact (miss k ek kk).elim
  obtain ⟨u,eu⟩ := p.1.1 e
  obtain ⟨v,uv⟩ := p.1.1 u
  have vk := hit Eq Eq (repeat_paired.mpr (sc_refl Q)) e k u v rfl rfl eu uv
  have move := repeat_paired.mpr (sc_join (repeat_paired.mp p) (repeat_paired.mp p))
  have raw : RawRead Q e e k k := ⟨ek,raw_self,.inr ⟨_,_,v,move,⟨u,eu,uv⟩,vk⟩⟩
  obtain ⟨_,_,q,ek'⟩ := (axisread_image sym ee raw).resolve_left (fun z => z k kk)
  have ex := local_incidence ((q.1.2.2 ek' x).mpr (local_incidence kx))
  have eo : Contact.A Q e o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  have same : Contact.Agree Q e x o := fun t et =>
    ⟨fun xt => (quiet t (local_incidence ((q.1.2.2 ek' t).mp (local_incidence et))) xt).elim,
     fun ot => (zero t ot).elim⟩
  have edge := transit_edge (x:=x) (y:=x) fi off ee (fun _ _ => Iff.rfl) ex eo
    (fun _ _ => Iff.rfl) same
  have row := recenter_cancel ret (recenter_local ee edge)
  exact fun t xt => zero t ((row t).mp xt)


/-- Aligned detection is now a consequence. -/
theorem opposed_own (sym : ∀ x y, Q x y → Q y x)
    (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j)
    (kk : Q k k) (kx : Contact.A Q k x) :
    Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H k i ∧ Q i x := by
  rcases read k x kk with miss|⟨_,_,p,hit⟩
  · exact .inl (opposed_blank sym ret read kk kx miss)
  obtain ⟨u,ku⟩ := p.1.1 k
  obtain ⟨v,uv⟩ := p.1.1 u
  exact .inr ⟨_,_,v,repeat_paired.mpr (sc_join (repeat_paired.mp p) (repeat_paired.mp p)),
    ⟨u,ku,uv⟩,hit Eq Eq (repeat_paired.mpr (sc_refl Q)) k x u v rfl rfl ku uv⟩


/-- If an image of k hits both x and a, no test of k can
    distinguish those columns. -/
theorem opposed_column (p : Contact.Paired Q H G)
    (kb : H k b) (bx : Q b x) (ba : Q b a) : Contact.Match Q k x k a := by
  intro A B q i j ki kj
  have bi := local_incidence ((p.1.2.2 kb i).mp
    (local_incidence ((q.1.2.2 ki k).mp (.inl am_refl))))
  have ij := contactlaw_image q am_refl ki kj
  exact Iff.trans ⟨fun ix => (ge_touch (frame_direction.mp bi) bx ix a).mp ba,
    fun ia => (ge_touch (frame_direction.mp bi) ba ia x).mp bx⟩ (ij a)


/-- The two opposite readings come from the two legs of the same
    change. For silence use a blank obtained from horizontal return. -/
theorem opposed_pair (sym : ∀ x y, Q x y → Q y x)
    (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j)
    (kk : Q k k) (x : X) :
    ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧ Contact.Match Q k x v u := by
  rcases read k x kk with miss|⟨H,G,p,hit⟩
  · obtain ⟨o,_,zero,_⟩ := (recenter_split.mp ret).1 k k k kk
    refine ⟨o,o,.inr (fun ⟨t,_,ot⟩ => zero t ot),?_,?_⟩
    · exact raw_chain (raw_transpose sym (reread_null (a:=k) (e:=o) sym zero zero).2.1)
        (reread_null (a:=o) (e:=k) sym zero zero).2.1
    intro A B q i j ki _
    exact ⟨fun ix => (miss i ((q.1.2.2 ki k).mp (.inl am_refl)) (sym _ _ ix)).elim,
      fun jo => (zero j (sym _ _ jo)).elim⟩
  obtain ⟨r,kr⟩ := p.1.1 k
  obtain ⟨b,rb⟩ := p.1.1 r
  obtain ⟨u,ku⟩ := p.2.1.1 k
  obtain ⟨a,ua⟩ := p.2.1.1 u
  obtain ⟨v,vk⟩ := p.1.2.1 k
  have bx := hit Eq Eq (repeat_paired.mpr (sc_refl Q)) k x r b rfl rfl kr rb
  have ba := (p.2.2 rb ua).mp ((p.2.2 kr ku).mp kk)
  have m := repeat_paired.mp p
  have sq := repeat_paired.mpr (sc_join m m)
  have same := opposed_column sq (k:=k) (b:=b) ⟨r,kr,rb⟩ bx ba
  exact ⟨u,v,(p.2.1.2.2 ku k).mp (.inl am_refl),
    raw_flip (opposed_preserve sym read kk (repeat_paired.mpr (sc_swap sym m)) ku vk),
    raw_chain same (opposed_preserve sym read kk (repeat_paired.mpr (rb_shift_back m)) vk ua)⟩


/-- Recover the previous contact test before constructing the
    solution. Neither endpoint name needs to be unique. -/
theorem opposed_forward (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) := by
  obtain ⟨sym,ret,read⟩ := opposed_split h
  intro x k t
  constructor
  · intro kt
    obtain ⟨o,d,zero,l⟩ := (recenter_split.mp ret).1 x k t kt
    refine ⟨o,d,k,zero,l,recenter_rev l,sym _ _ kt,?_⟩
    intro kk
    obtain ⟨u,v,ku,uv,m⟩ := opposed_pair sym ret read kk x
    exact ⟨fun kx => opposed_own sym ret read kk kx,u,v,ku,uv,fun _ _ p _ _ ki xj =>
      raw_chain (raw_flip (opposed_preserve sym read kk p ki xj)) m⟩
  rintro ⟨o,d,z,zero,l,r,tz,_⟩
  exact (ret x k t).mpr ⟨o,d,z,zero,l,r,sym _ _ tz⟩


/-- Conversely, a detectable column is hit by some image of k.
    Take a root of that image. The same root works in every test. -/
theorem opposed_backward (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j := by
  have joint := unitrow_joint.mp (axisread_extract h)
  have sym := unitrow_symmetry joint
  intro k x kk
  obtain ⟨a,r⟩ := unitrow_read joint kk x
  rcases r.2.2 with blank|⟨_,_,b,p,kb,bx⟩
  · exact .inl ((reread_blank sym (unitrow_orbit joint) k k x a kk r).mp blank)
  have axis := frame_direction.mp ((p.1.2.2 kb k).mp (.inl am_refl))
  obtain ⟨H,G,c,pair,kc,cb⟩ := (repeat_roots sym kk (unitrow_run joint kk) b axis).resolve_left
    (fun z => z x bx)
  refine .inr ⟨H,G,repeat_paired.mpr pair,?_⟩
  intro A B q i j u v ki xj iu uv
  have same := unitrow_invariant joint kk q ki xj
  exact (same _ _ (repeat_paired.mpr (sc_join pair pair)) b v ⟨c,kc,cb⟩ ⟨u,iu,uv⟩).mp bx


/-- The very same test works at all live rows, including rows that
    miss themselves. The blank names both kinds of zero reading. -/
theorem opposed_all (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v) := by
  have joint := unitrow_joint.mp (axisread_extract h)
  have sym := unitrow_symmetry joint
  have read := opposed_backward h
  intro x k t
  constructor
  · intro kt
    obtain ⟨o,d,zero,l⟩ := (recenter_split.mp joint.2).1 x k t kt
    refine ⟨o,d,k,zero,l,recenter_rev l,sym _ _ kt,?_⟩
    obtain ⟨e,_,_,ee,ek,_⟩ := unitrow_cover joint.2 kt
    obtain ⟨_,_,p,ek'⟩ := unitrow_reach joint.1 ee kt ek
    obtain ⟨y,yx⟩ := p.2.1.2.1 x
    rcases read e y ee with miss|⟨H,G,m,hit⟩
    · left
      intro a ka
      obtain ⟨b,ba⟩ := p.1.2.1 a
      have ea := local_incidence ((p.1.2.2 ek' a).mpr (local_incidence ka))
      have eb := (p.1.2.2 ba e).mpr ea
      exact ⟨fun xa => (miss b eb (sym _ _ ((p.2.2 ba yx).mpr (sym _ _ xa)))).elim,
        fun oa => (zero a oa).elim⟩
    refine .inr ⟨H,G,m,?_⟩
    intro A B q i j u v ki xj iu vj
    have r := repeat_paired.mpr (sc_join (repeat_paired.mp p) (repeat_paired.mp q))
    exact (opposed_twice m).mpr
      (fun a b ia ab => hit _ _ r i j a b ⟨k,ek',ki⟩ ⟨x,yx,xj⟩ ia ab) u v iu vj
  rintro ⟨o,d,z,zero,l,r,tz,_⟩
  exact (joint.2 x k t).mpr ⟨o,d,z,zero,l,r,sym _ _ tz⟩


/-- Before selection the uniform comparison already gives the two
    outputs at a common frame, and the preservation used for selection. -/
theorem opposed_inputs (h : (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  axisread_inputs ⟨h.1,opposed_forward h.2⟩


/-- This is the same selection at every unit, with the same two cubic
    graphs. Membership is obtained after the graphs have been recovered. -/
theorem opposed_select (h : (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) ∧
      ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨mark,all⟩ := axisread_select ⟨h.1,opposed_forward h.2⟩
  refine ⟨mark,?_⟩
  intro e ee add mul S C B
  obtain ⟨graphs,links,powers,_⟩ := all e ee
  have recovered := opposed_all (axisread_criterion.mp ⟨e,C,B,ee,graphs.1⟩).2
  exact ⟨graphs,links,powers,(hs_member_rule graphs.1 _).mp ⟨recovered,hs_member_rule graphs.1⟩⟩

variable {K L : X → X → X → Prop}
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHActiveLink
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q H G A B P R : X → X → Prop}
variable {e f i j k t u v w x y z a b c d : X}

theorem active_rev (h : ActiveLink Q x y u v) : ActiveLink Q u v x y :=
  fun B good => (h B good).symm


theorem active_join (h : ActiveLink Q x y u v) (g : ActiveLink Q u v i j) :
    ActiveLink Q x y i j :=
  fun B good => (h B good).trans (g B good)


theorem active_of_link (h : PairLink Q x y u v) : ActiveLink Q x y u v :=
  fun B good => h B (fun e ee f i fi miss k r s a b ke =>
    good e ee f i fi miss k r s a b (fun quiet => quiet e (.inl am_refl) ke))


/-- Return through either kind of link produces an actual contact in the
    reading direction, even when all we know is the negation of silence. -/
theorem active_normal (L : X → X → X → X → Prop)
    (back : ∀ {r s a b}, L r s a b → L a b r s)
    (join : ∀ {r s a b p q}, L r s a b → L a b p q → L r s p q)
    (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      L x k d o ∧ L d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    ∀ e k, Q e e → ¬ (∀ t, Contact.A Q e t → ¬ Q k t) →
      ∃ w, Q w e ∧ ∀ a, Contact.A Q w a ↔ Contact.A Q k a := by
  have go {r s b t : X} (l : L r s r b) (st : Q s t) : Q b t := by
    obtain ⟨o,d,z,zero,left,rest⟩ := (h r s t).mp st
    exact (h r b t).mpr ⟨o,d,z,zero,join (back l) left,rest⟩
  have same {r s b : X} (l : L r s r b) : Contact.Row Q s b :=
    fun _ => ⟨go l,go (back l)⟩
  have sym (a b : X) (ab : Q a b) : Q b a := by
    obtain ⟨_,_,c,_,l,r,bc,_⟩ := (h a a b).mp ab
    obtain ⟨o,d,u,zero,left,right,cu,test⟩ := (h b b c).mp bc
    exact (h b b a).mpr ⟨o,d,u,zero,left,right,(same (join l r) u).mpr cu,test⟩
  intro e k ee active
  obtain ⟨o,d,z,zero,left,right,_,test⟩ := (h k e e).mp ee
  have ez := same (join left right)
  rcases test with quiet|⟨H,G,p,hit⟩
  · apply False.elim
    apply active
    intro t et kt
    have zt := local_incidence (frame_direction.mpr
      (am_along (frame_direction.mp (local_incidence et)) ez))
    exact zero t ((quiet t zt).mp kt)
  obtain ⟨u,zu⟩ := p.1.1 z
  obtain ⟨v,vk⟩ := p.2.1.2.1 k
  obtain ⟨w,wv⟩ := p.2.1.2.1 v
  have uv := hit Eq Eq (repeat_paired.mpr (sc_refl Q)) z k u v rfl rfl zu vk
  have zw := (p.2.2 zu wv).mpr uv
  refine ⟨w,sym e w ((ez w).mpr zw),?_⟩
  intro a
  have dir := (p.2.1.2.2 wv a).trans (p.2.1.2.2 vk a)
  exact ⟨fun wa => local_incidence (dir.mp (local_incidence wa)),
    fun ka => local_incidence (dir.mpr (local_incidence ka))⟩


/-- Changing the reference within its direction leaves both projected
    readings untouched. The resulting links agree on every pair. -/
theorem active_links (normal : ∀ e k, Q e e → ¬ (∀ t, Contact.A Q e t → ¬ Q k t) →
      ∃ w, Q w e ∧ ∀ a, Contact.A Q w a ↔ Contact.A Q k a) :
    ∀ x y u v, ActiveLink Q x y u v ↔ PairLink Q x y u v := by
  intro x y u v
  refine ⟨?_,active_of_link⟩
  intro link B good
  apply link
  intro e ee f i fi miss k r s a b active rs ea eb ra sb
  obtain ⟨w,we,dir⟩ := normal e k ee active
  exact good e ee f i fi miss w r s a b we rs ea eb
    (fun t wt => ra t ((dir t).mp wt)) (fun t wt => sb t ((dir t).mp wt))


theorem active_forward (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v) := by
  have links := active_links (active_normal (ActiveLink Q) active_rev active_join h)
  intro x k t
  apply (h x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,rest⟩
    exact ⟨o,d,z,zero,(links _ _ _ _).mp l,(links _ _ _ _).mp r,rest⟩
  rintro ⟨o,d,z,zero,l,r,rest⟩
  exact ⟨o,d,z,zero,active_of_link l,active_of_link r,rest⟩


theorem active_equivalent :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) ↔
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) := by
  refine ⟨active_forward,?_⟩
  intro h
  have links := active_links (active_normal (PairLink Q) recenter_rev recenter_join h)
  intro x k t
  apply (h x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,rest⟩
    exact ⟨o,d,z,zero,active_of_link l,active_of_link r,rest⟩
  rintro ⟨o,d,z,zero,l,r,rest⟩
  exact ⟨o,d,z,zero,(links _ _ _ _).mp l,(links _ _ _ _).mp r,rest⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCheckpoint
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e f : X}

/-- The old step premise already says that the step is total and
    preserves and reflects every directional comparison. -/
theorem checkpoint_step :
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ↔
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    ∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v) := by
  constructor
  · intro rule
    have self (k x : X) := (rule k x x).mp (fun _ _ => Iff.rfl)
    have same (k x u v : X) (xu : LocalStep Q e f x u) (xv : LocalStep Q e f x v) :
        Contact.Agree Q k u v := by
      obtain ⟨_,_,all⟩ := self k x
      exact fun t ht => (all u xu t ht).symm.trans (all v xv t ht)
    constructor
    · intro x
      obtain ⟨u,xu,_⟩ := self e x
      exact ⟨u,xu⟩
    intro k x y u v xu yv
    constructor
    · intro h
      obtain ⟨w,xw,all⟩ := (rule k x y).mp h
      exact fun t ht => (same k x u w xu xw t ht).trans (all v yv t ht)
    intro h
    exact (rule k x y).mpr ⟨u,xu,fun w yw t ht =>
      (h t ht).trans (same k y v w yv yw t ht)⟩
  rintro ⟨total,compare⟩ k x y
  constructor
  · intro h
    obtain ⟨u,xu⟩ := total x
    exact ⟨u,xu,fun v yv => (compare k x y u v xu yv).mp h⟩
  rintro ⟨u,xu,all⟩
  obtain ⟨v,yv⟩ := total y
  exact (compare k x y u v xu yv).mpr (all v yv)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBeforeSelection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e : X}
section Forward
variable (ret : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v))
include ret

/-- A contact anywhere suffices for a unit. Recognition of a row
    holds even without a positive entry or a decision about emptiness. -/
theorem before_selection_point :
    ((∃ x y, Q x y) ↔ ∃ e, Q e e) ∧
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  have live (h : ∃ x y, Q x y) := opposed_inputs ⟨h,ret⟩
  have point (h : ∃ x y, Q x y) :
      ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
    obtain ⟨⟨i,ii⟩,all⟩ := live h
    obtain ⟨sym,_,norm,_⟩ := all i ii
    exact normalize_point sym norm
  refine ⟨⟨fun h => (live h).1,fun ⟨i,ii⟩ => ⟨i,i,ii⟩⟩,?_⟩
  intro k x
  refine ⟨fun r => ⟨.inl r,fun t _ => r t⟩,?_⟩
  intro agree t
  exact ⟨fun xt => ((point ⟨x,t,xt⟩ k x).mpr agree t).mp xt,
         fun kt => ((point ⟨k,t,kt⟩ k x).mpr agree t).mpr kt⟩


/-- At every unit, derive the December 17 tests and the three motion
    laws together. The second mark is the same throughout. -/
theorem before_selection_at (ee : Q e e) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  have readings := unitrow_expand (axisread_extract (opposed_forward ret))
  have cells := table_cells (recenter_at readings ee).1
  have input := (opposed_inputs ⟨⟨e,e,ee⟩,ret⟩).2 e ee
  obtain ⟨sym,loop,reach,point,f,ff,see,each,forward⟩ := normalize_inputs input
  obtain ⟨rot,fe,inv,step,_⟩ := shared_motion
    ⟨sym,loop,reach,point,ff,see,each,forward⟩
  refine ⟨cells,f,ff,step,?_,each,(checkpoint_step.mp step).2,rot,fe,inv⟩
  have run := ((raw_whole sym loop).mp (self_return_iff.mp cells).2.2).1
  have one := spin_trials sym loop run rot fe step
  have quiet := (spin_quiet sym).mpr fe.1
  intro k x
  exact ((before_selection_point ret).2 k x).symm.trans
    (blank_same sym loop run ff quiet step one x k)


/-- The entire older input, with no appeal to existence, uniqueness
    or the rule for recording propositions in the solution. -/
theorem before_selection_tests (ee : Q e e) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) := by
  obtain ⟨cells,f,ff,step,turn,_⟩ := before_selection_at ret ee
  exact ⟨cells,f,ff,step,turn⟩

end Forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHViewsForward
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f : X}

/-- Read all the contacts back in reverse. Symmetry follows
    before evaluating the final test or constructing any motions. -/
theorem views_symmetry (F : X → X → X → Prop)
    (ret : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧ F z x o) :
    ∀ x y, Q x y → Q y x := by
  intro a b ab
  obtain ⟨o,d,c,_,l,r,bc,_⟩ := (ret a a b).mp ab
  obtain ⟨p,s,u,zero,left,right,cu,test⟩ := (ret b b c).mp bc
  obtain ⟨w,v,t,blank,m,rest⟩ := (ret a c u).mp cu
  have au := (ret a a u).mpr ⟨w,v,t,blank,active_join (active_join l r) m,rest⟩
  exact (ret b b a).mpr ⟨p,s,u,zero,left,right,au,test⟩

section Forward
variable (ret : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j))
include ret

/-- The old normalized comparison is now a conclusion. -/
theorem views_forward :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v) := by
  have sym := views_symmetry (Q:=Q) (fun z x o => Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j) ret
  apply active_forward
  intro x k t
  apply (ret x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,tz,test⟩
    exact ⟨o,d,z,zero,l,r,tz,test.imp_right (views_cross sym).mp⟩
  rintro ⟨o,d,z,zero,l,r,tz,test⟩
  exact ⟨o,d,z,zero,l,r,tz,test.imp_right (views_cross sym).mpr⟩


/-- A unit exists in exactly the nonempty case. At every unit one
    second mark works for both motions and for every direction. -/
theorem views_motion_laws :
    ((∃ x y, Q x y) ↔ ∃ e, Q e e) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    ∀ e, Q e e → ∃ f, Q f f ∧
      (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
      (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
        (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
      hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
      ∀ x y, PathTurn Q f e x y ↔
        ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  have old := views_forward ret
  obtain ⟨mark,point⟩ := before_selection_point old
  refine ⟨mark,point,?_⟩
  intro e ee
  obtain ⟨_,f,ff,_,_,each,agree,rot,fe,inv⟩ := before_selection_at old ee
  exact ⟨f,ff,each,agree,rot,fe,inv⟩

end Forward

theorem views_equivalent :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j)) ↔
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) := by
  refine ⟨views_forward,?_⟩
  intro old x k t
  have sym := (opposed_split old).1
  apply (active_equivalent.mpr old x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,tz,test⟩
    exact ⟨o,d,z,zero,l,r,tz,test.imp_right (views_cross sym).mpr⟩
  rintro ⟨o,d,z,zero,l,r,tz,test⟩
  exact ⟨o,d,z,zero,l,r,tz,test.imp_right (views_cross sym).mp⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBareProjection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {x y z i k t a b e f g : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
    ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
include bare

theorem bare_symmetric : ∀ x y, Q x y → Q y x := by
  apply views_symmetry (Q:=Q) (fun _ _ _ => True)
  intro x k t
  apply (bare x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,tz⟩
    exact ⟨o,d,z,zero,l,r,tz,True.intro⟩
  rintro ⟨o,d,z,zero,l,r,tz,_⟩
  exact ⟨o,d,z,zero,l,r,tz⟩


theorem bare_projection_cancel (link : ActiveLink Q x y x z) : Contact.Row Q y z := by
  have go {u v s : X} (l : ActiveLink Q x u x v) (us : Q u s) : Q v s := by
    obtain ⟨o,d,w,zero,left,rest⟩ := (bare x u s).mp us
    exact (bare x v s).mpr ⟨o,d,w,zero,active_join (active_rev l) left,rest⟩
  exact fun _ => ⟨go link,go (active_rev link)⟩


/-- A joint projection keeping its first row can only rename the second. -/
theorem bare_project (ee : Q e e) (fi : Q f i)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (active : ¬ (∀ t, Contact.A Q e t → ¬ Q k t))
    (xy : Contact.Agree Q f x y) (ex : Contact.A Q e x)
    (eb : Contact.A Q e b) (yb : Contact.Agree Q k y b) :
    Contact.Row Q y b :=
  bare_projection_cancel bare (x:=x) (fun _ good =>
    good e ee f i fi off k x y x b active xy ex eb (fun _ _ => Iff.rfl) yb)


/-- Apply the link invariant to a pair starting at a blank. -/
theorem bare_cover (hit : Q y t) :
    ∃ e f i, Q e e ∧ Contact.A Q e y ∧ Q f i ∧ ∀ a, Contact.A Q e a → ¬ Q f a := by
  obtain ⟨o,_,_,zero,_⟩ := (bare y y t).mp hit
  obtain ⟨w,d,_,blank,link,_⟩ := (bare o y t).mp hit
  let B := fun r s => Origin Q s ∨ (Origin Q r →
    ∃ e f i, Q e e ∧ Contact.A Q e s ∧ Q f i ∧ ∀ u, Contact.A Q e u → ¬ Q f u)
  have same : B o y ↔ B d w := by
    apply link
    intro e ee f i fi off k r s p q active rs _ eq _ sq
    refine ⟨fun _ => .inr (fun _ => ⟨e,f,i,ee,eq,fi,off⟩),fun _ => .inr ?_⟩
    intro zr
    have er : Contact.A Q e r := .inr (fun ⟨u,_,ru⟩ => zr u ru)
    have row := bare_project bare ee fi off active rs er eq sq
    exact ⟨e,f,i,ee,views_replace eq (fun u => (row u).symm),fi,off⟩
  exact ((same.mpr (.inl blank)).resolve_left (fun zy => zy t hit)) zero


/-- Any active direction separates all rows on the projecting axis. -/
theorem bare_separate (ee : Q e e) (fi : Q f i)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (active : ¬ (∀ t, Contact.A Q e t → ¬ Q k t))
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (same : Contact.Agree Q k a b) :
    Contact.Row Q a b :=
  bare_project bare ee fi off active (x:=a) (fun _ _ => Iff.rfl) ea eb same


/-- Common contact forces agreement on its direction. -/
theorem bare_meeting_reading (xt : Q x t) (yt : Q y t) : Contact.Agree Q t x y := by
  have sym := bare_symmetric bare
  intro a ta
  rcases ta with row|apart
  · exact ⟨fun _ => sym a y ((row y).mpr (sym y t yt)),
      fun _ => sym a x ((row x).mpr (sym x t xt))⟩
  exact ⟨fun xa => (apart ⟨x,sym x t xt,sym x a xa⟩).elim,
    fun ya => (apart ⟨y,sym y t yt,sym y a ya⟩).elim⟩


/-- Every live row on the axis is detected by each active direction.
    The conclusion is the negation of silence, constructively. -/
theorem bare_active (ee : Q e e) (fi : Q f i)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (active : ¬ (∀ t, Contact.A Q e t → ¬ Q k t))
    (ex : Contact.A Q e x) (xt : Q x t) :
    ¬ (∀ a, Contact.A Q k a → ¬ Q x a) := by
  obtain ⟨o,_,_,zero,_⟩ := (bare x x t).mp xt
  intro silent
  have eo : Contact.A Q e o := .inr (fun ⟨u,_,ou⟩ => zero u ou)
  have same : Contact.Agree Q k x o :=
    fun u ku => ⟨fun xu => (silent u ku xu).elim,fun ou => (zero u ou).elim⟩
  exact zero t ((bare_separate bare ee fi off active ex eo same t).mp xt)


/-- If a live row is silent on k, then k is silent on every
    projecting axis covering that row. -/
theorem bare_silent (ee : Q e e) (fi : Q f i)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (ex : Contact.A Q e x) (xt : Q x t)
    (silent : ∀ a, Contact.A Q k a → ¬ Q x a) :
    ∀ a, Contact.A Q e a → ¬ Q k a :=
  fun a ea ka => bare_active bare ee fi off (k:=k) (fun miss => miss a ea ka) ex xt silent


theorem bare_polar (ee : Q e e) (fi : Q f i)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t) :
    ∃ g, Q g g ∧ Contact.A Q g f ∧ (∀ t, Contact.A Q e t → ¬ Q g t) ∧
      (∀ t, Contact.A Q g t → ¬ Q e t) := by
  obtain ⟨g,h,j,gg,gf,hj,away⟩ := bare_cover bare fi
  have other := bare_silent bare gg hj away gf fi off
  exact ⟨g,gg,gf,bare_silent bare ee fi off (x:=e) (.inl (fun _ => Iff.rfl)) ee other,other⟩


theorem bare_unit (live : ∃ x y, Q x y) :
    ∃ e f, Q e e ∧ Q f f ∧ (∀ t, Contact.A Q e t → ¬ Q f t) ∧
      (∀ t, Contact.A Q f t → ¬ Q e t) := by
  obtain ⟨x,y,xy⟩ := live
  obtain ⟨e,f,i,ee,_,fi,off⟩ := bare_cover bare xy
  obtain ⟨g,gg,_,left,right⟩ := bare_polar bare ee fi off
  exact ⟨e,g,ee,gg,left,right⟩


/-- Two rows silent on the same live direction and sharing a
    positive column coincide. The reference need not be a unit. -/
theorem bare_silent_meet (fi : Q f i)
    (left : ∀ t, Contact.A Q f t → ¬ Q x t)
    (right : ∀ t, Contact.A Q f t → ¬ Q y t)
    (xt : Q x t) (yt : Q y t) : Contact.Row Q x y := by
  obtain ⟨e,h,j,ee,ex,hj,off⟩ := bare_cover bare xt
  have ef := bare_silent bare ee hj off ex xt left
  have same : Contact.Agree Q f x y := fun a fa =>
    ⟨fun xa => (left a fa xa).elim,fun ya => (right a fa ya).elim⟩
  have row := bare_project bare ee fi ef (k:=t)
    (fun quiet => quiet x ex (bare_symmetric bare x t xt)) same
    ex ex (bare_meeting_reading bare yt xt)
  exact fun a => (row a).symm


/-- The two transverse directions detect the blank row jointly. -/
theorem bare_transverse_blank (ee : Q e e) (fi : Q f i)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (left : ∀ a, Contact.A Q e a → ¬ Q x a)
    (right : ∀ a, Contact.A Q f a → ¬ Q x a) : Origin Q x := by
  obtain ⟨o,_,_,zero,_⟩ := (bare x e e).mp ee
  have eo : Contact.A Q e o := .inr (fun ⟨a,_,oa⟩ => zero a oa)
  have ox : Contact.Agree Q f o x := fun a fa =>
    ⟨fun oa => (zero a oa).elim,fun xa => (right a fa xa).elim⟩
  have xo : Contact.Agree Q e x o := fun a ea =>
    ⟨fun xa => (left a ea xa).elim,fun oa => (zero a oa).elim⟩
  have row := bare_project bare ee fi off (k:=e)
    (fun silent => silent e (.inl (fun _ => Iff.rfl)) ee) ox eo eo xo
  exact fun a xa => zero a ((row a).mp xa)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHProjectionPoint
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {x y z i k t a b e f g u v d o w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
    ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
include bare

/-- Both slots coincide as rows before a chain of joint projections
    exactly when they do afterwards. For the reverse direction use
    the same projection with the first input repeated. -/
theorem projection_diagonal (link : ActiveLink Q x y u v) :
    Contact.Row Q x y ↔ Contact.Row Q u v := by
  apply link (Contact.Row Q)
  intro e ee f i fi off k r s a b active rs ea eb ra sb
  constructor
  · intro row
    exact bare_separate bare ee fi off active ea eb
      (fun t kt => (ra t kt).symm.trans ((row t).trans (sb t kt)))
  intro row
  have edge : ActiveLink Q r s a b :=
    fun _ good => good e ee f i fi off k r s a b active rs ea eb ra sb
  have twin : ActiveLink Q r r a b :=
    fun _ good => good e ee f i fi off k r r a b active (fun _ _ => Iff.rfl) ea eb ra
      (fun t kt => (ra t kt).trans (row t))
  exact bare_projection_cancel bare (active_join twin (active_rev edge))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHProjectionDifference
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {x y z i k t a b e f g u v d o w : X}

/-- Reversing the two slots of every projection preserves the link. -/
theorem projection_flip (link : ActiveLink Q x y u v) : ActiveLink Q y x v u :=
  fun B good => link (fun a b => B b a)
    (fun e ee f i fi off k r s a b active rs ea eb ra sb =>
      good e ee f i fi off k s r b a active (fun t ft => (rs t ft).symm) eb ea sb ra)


/-- A pair linked to a different second row can be renamed freely.
    The invariant allows an exception only at the far endpoint.
    At either end of a single projection one can change both names. -/
theorem projection_rename (link : ActiveLink Q x y u v) (diff : ¬ Contact.Row Q y v)
    (xa : Contact.Row Q x a) (yb : Contact.Row Q y b) : ActiveLink Q x y a b := by
  let P := fun r s => Contact.Row Q s v ∨
    ∀ p q, Contact.Row Q r p → Contact.Row Q s q → ActiveLink Q r s p q
  have same : P x y ↔ P u v := by
    apply link
    intro e ee f i fi off k r s m n active rs em en rm sn
    have edge : ActiveLink Q r s m n :=
      fun _ good => good e ee f i fi off k r s m n active rs em en rm sn
    constructor
    · intro _
      right
      intro p q mp nq
      apply active_join (active_rev edge)
      exact fun _ good => good e ee f i fi off k r s p q active rs
        (views_replace em mp) (views_replace en nq)
        (fun t kt => (rm t kt).trans (mp t)) (fun t kt => (sn t kt).trans (nq t))
    intro _
    right
    intro p q rp sq
    apply active_join edge
    apply active_rev
    exact fun _ good => good e ee f i fi off k p q m n active
      (fun t ft => (rp t).symm.trans ((rs t ft).trans (sq t))) em en
      (fun t kt => (rp t).symm.trans (rm t kt)) (fun t kt => (sq t).symm.trans (sn t kt))
  exact ((same.mpr (.inl (fun _ => Iff.rfl))).resolve_left diff) a b xa yb

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
    ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
include bare

/-- Every point can be displaced by subtracting a live row, using
    any given name of the blank as the second output. -/
theorem projection_difference (zero : Origin Q o) (kt : Q k t) (x : X) :
    ∃ d, ActiveLink Q x k d o := by
  obtain ⟨w,d,_,blank,link,_⟩ := (bare x k t).mp kt
  have diff : ¬ Contact.Row Q w k := fun same => blank t ((same t).mpr kt)
  have wo : Contact.Row Q w o :=
    fun i => ⟨fun h => (blank i h).elim,fun h => (zero i h).elim⟩
  exact ⟨d,active_join link (projection_rename (active_rev link) diff (fun _ => Iff.rfl) wo)⟩


/-- The displacement vanishes exactly on the diagonal, with no
    liveness test on either input. -/
theorem projection_zero (zero : Origin Q o) (link : ActiveLink Q x y d o) :
    Origin Q d ↔ Contact.Row Q x y := by
  apply Iff.trans _ (projection_diagonal bare link).symm
  exact ⟨fun z i => ⟨fun h => (z i h).elim,fun h => (zero i h).elim⟩,
    fun row i h => zero i ((row i).mp h)⟩


/-- A common ordered pair fixes its first output at a fixed second
    output. This cancellation also applies to nonblank endpoints. -/
theorem projection_unique (left : ActiveLink Q x y u o) (right : ActiveLink Q x y v o) :
    Contact.Row Q u v :=
  bare_projection_cancel bare (projection_flip (active_join (active_rev left) right))


/-- The value is independent of the name used for the blank.
    Two pairs have the same difference exactly when linked. -/
theorem projection_compare (zero : Origin Q o) (blank : Origin Q w) (yt : Q y t)
    (left : ActiveLink Q x y a o) (right : ActiveLink Q u v b w) :
    ActiveLink Q x y u v ↔ Contact.Row Q a b := by
  have diff : ¬ Contact.Row Q o y := fun same => zero t ((same t).mpr yt)
  have ow : Contact.Row Q o w :=
    fun i => ⟨fun h => (zero i h).elim,fun h => (blank i h).elim⟩
  constructor
  · intro link
    have other : ActiveLink Q x y a w :=
      active_join left (projection_rename (active_rev left) diff (fun _ => Iff.rfl) ow)
    exact projection_unique bare other (active_join link right)
  intro ab
  exact active_join left (active_join (projection_rename (active_rev left) diff ab ow)
    (active_rev right))


/-- Conjugating a displacement by reversal gives its opposite.
    Reversal twice gives the original row. -/
theorem projection_opposite (zero : Origin Q o) (kt : Q k t) :
    ∃ n, ActiveLink Q o k n o ∧ ¬ Origin Q n ∧
      ∀ m, ActiveLink Q o n m o ↔ Contact.Row Q k m := by
  obtain ⟨n,l⟩ := projection_difference bare zero kt o
  have live : ¬ Origin Q n := fun z => zero t (((projection_zero bare zero l).mp z t).mpr kt)
  have reverse := active_rev (projection_flip l)
  refine ⟨n,l,live,fun m => ⟨projection_unique bare reverse,?_⟩⟩
  intro km
  exact active_join reverse (projection_rename (active_rev reverse)
    (fun same => live (fun i h => zero i ((same i).mpr h))) km (fun _ => Iff.rfl))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHViewsFixed
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f : X}

theorem views_self (Q : X → X → Prop) : SameViews Q Q :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩


theorem views_substitute (h : ∀ x y, R x y ↔ S x y) (k : X) (p : X → Prop) :
    VisibleRows R k p → VisibleRows S k p := by
  rintro ⟨x,kx,row⟩
  exact ⟨x,views_by_columns (fun i => ⟨i,fun t => (h t i).symm⟩) kx,
    fun t => (h x t).symm.trans (row t)⟩


theorem views_congr (m : SameViews Q R) (h : ∀ x y, R x y ↔ S x y) : SameViews Q S := by
  have eq {A B : X → X → Prop} (ab : ∀ x y, A x y ↔ B x y) (k : X) (p : X → Prop) :
      VisibleRows A k p ↔ VisibleRows B k p :=
    ⟨views_substitute ab k p,views_substitute (fun x y => (ab x y).symm) k p⟩
  exact ⟨fun k p => (m.1 k p).trans (eq h k p),
    fun k p => (m.2 k p).trans (eq (fun x y => h y x) k p)⟩

section Reproduction
variable (ret : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j))
include ret

/-- Reading any table at the corresponding names in a second table
    preserves every entry. No particular unit is prescribed. -/
theorem views_invariant (m : SameViews Q R) (s : SameViews Q S)
    (zi : ∀ t, S z t ↔ Q i t) (xj : ∀ t, Q t x ↔ S t j) : R z x ↔ R i j := by
  have old := views_forward ret
  have joint := unitrow_joint.mp (axisread_extract (opposed_forward old))
  have sym := unitrow_symmetry joint
  have p := views_paired sym m
  obtain ⟨a,za⟩ := p.1.1 z
  obtain ⟨b,ib⟩ := p.1.1 i
  have useUnit {c d : X} (cd : Q c d) : Q a x ↔ Q b j := by
    obtain ⟨_,_,_,ee,_⟩ := unitrow_cover joint.2 cd
    exact (reread_invariant.mp (unitrow_order joint ee) _ _ (views_paired sym s)
      z x i j zi xj) _ _ p a b za ib
  exact (za x).trans (Iff.trans ⟨fun ax => (useUnit ax).mp ax,
    fun bj => (useUnit bj).mpr bj⟩ (ib j).symm)


/-- Any table with the specified views is the result of a repeated
    reading. The same witness works for the whole table at once. -/
theorem views_root (live : ∃ x y, Q x y) (m : SameViews Q R) :
    ∃ T, SameViews Q T ∧ ∀ x y, R x y ↔ ReadThrough Q T T x y := by
  have sym := (opposed_split (views_forward ret)).1
  obtain ⟨e,ee⟩ := (views_motion_laws ret).1.mp live
  have cells := (before_selection_tests (views_forward ret) ee).1
  obtain ⟨H,G,p,first,_,_,_⟩ := reread_square cells _ _ (views_paired sym m)
  obtain ⟨T,t,row,_⟩ := views_table sym p
  refine ⟨T,t,?_⟩
  intro x y
  obtain ⟨v,xv⟩ := views_row (views_reverse m) x
  obtain ⟨w,xw,wv⟩ := first x v xv
  have ans := (xv y).trans (row w v wv y).symm
  refine ⟨fun xy => ⟨w,row x w xw,ans.mp xy⟩,?_⟩
  rintro ⟨u,xu,uy⟩
  have uw : Contact.Row Q u w := fun b => (xu b).symm.trans (row x w xw b)
  exact ans.mpr ((views_equal t uw y).mp uy)

end Reproduction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHViewsProduct
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f : X}

theorem views_through (s : SameViews Q S) (xi : ∀ a, R x a ↔ Q i a) :
    ReadThrough Q R S x y ↔ S i y := by
  refine ⟨?_,fun iy => ⟨i,xi,iy⟩⟩
  rintro ⟨j,xj,jy⟩
  exact (views_equal s (x:=j) (y:=i) (fun t => (xj t).symm.trans (xi t)) y).mp jy


theorem views_through_column (r : SameViews Q R) (yj : ∀ a, Q a y ↔ S a j) :
    ReadThrough Q R S x j ↔ R x y := by
  constructor
  · rintro ⟨i,xi,ij⟩
    exact (xi y).mpr ((yj i).mpr ij)
  intro xy
  obtain ⟨i,xi⟩ := views_row (views_reverse r) x
  exact ⟨i,xi,(yj i).mp ((xi y).mp xy)⟩


theorem views_product (sym : ∀ a b, Q a b → Q b a)
    (r : SameViews Q R) (s : SameViews Q S) : SameViews Q (ReadThrough Q R S) := by
  have p := views_paired sym r
  have q := views_paired sym s
  have join := repeat_paired.mpr (sc_join (repeat_paired.mp p) (repeat_paired.mp q))
  obtain ⟨W,w,row,_⟩ := views_table sym join
  apply views_congr w
  intro x y
  obtain ⟨i,xi⟩ := p.1.1 x
  obtain ⟨j,ij⟩ := q.1.1 i
  exact (row x j ⟨i,xi,ij⟩ y).trans (ij y).symm |>.trans (views_through s xi).symm


/-- Reading at Q recovers the entire output for admissible tables. -/
theorem views_right_unit (r : SameViews Q R) (z x : X) :
    ReadThrough Q R Q z x ↔ R z x :=
  views_through_column r (y:=x) (fun _ => Iff.rfl)


theorem views_commute_iff (t : SameViews Q T) (s : SameViews Q S) :
    (∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) ↔
    (∀ z x i j, (∀ a, S z a ↔ Q i a) → (∀ a, Q a x ↔ S a j) → (T z x ↔ T i j)) := by
  constructor
  · intro swap z x i j zi xj
    exact (views_through_column t xj).symm.trans ((swap z j).trans (views_through t zi))
  intro same z j
  obtain ⟨x,jx⟩ := views_row (views_transpose (views_reverse s)) j
  obtain ⟨i,zi⟩ := views_row (views_reverse s) z
  have xj : ∀ a, Q a x ↔ S a j := fun a => (jx a).symm
  exact (views_through_column t xj).trans ((same z x i j zi xj).trans (views_through t zi).symm)


/-- Composition is associative even for repeated row names. -/
theorem views_associate (r : SameViews Q R) (s : SameViews Q S) (t : SameViews Q T)
    (sym : ∀ a b, Q a b → Q b a) (x y : X) :
    ReadThrough Q (ReadThrough Q R S) T x y ↔ ReadThrough Q R (ReadThrough Q S T) x y := by
  obtain ⟨i,xi⟩ := views_row (views_reverse r) x
  obtain ⟨j,ij⟩ := views_row (views_reverse s) i
  have matchRow : ∀ a, ReadThrough Q R S x a ↔ Q j a :=
    fun a => (views_through s xi).trans (ij a)
  exact (views_through t matchRow).trans
    ((views_through (views_product sym s t) xi).trans (views_through t ij)).symm


theorem views_square_invariant (t : SameViews Q T) (s : SameViews Q S)
    (central : ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)
    (zi : ∀ a, S z a ↔ Q i a) (xj : ∀ a, Q a x ↔ S a j)
    (iu : ∀ a, T i a ↔ Q u a) : ReadThrough Q T T z x ↔ T u j := by
  obtain ⟨v,zv⟩ := views_row (views_reverse t) z
  have vu : ∀ a, S v a ↔ Q u a := fun a => (views_through s zv).symm.trans
    ((central z a).trans ((views_through t zi).trans (iu a)))
  exact (views_through t zv).trans ((views_commute_iff t s).mp central v x u j vu xj)


/-- In a nonempty returning table the family is exactly the
    squares of its central elements, with equalities on all entries. -/
theorem views_center (ret : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j))
    (live : ∃ x y, Q x y) : ∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y := by
  have sym := (opposed_split (views_forward ret)).1
  intro R
  constructor
  · intro r
    obtain ⟨T,t,sq⟩ := views_root ret live r
    exact ⟨T,t,sq,fun S s => (views_commute_iff t s).mpr
      (fun _ _ _ _ => views_invariant ret t s)⟩
  rintro ⟨T,t,sq,_⟩
  exact views_congr (views_product sym t t) (fun x y => (sq x y).symm)


/-- The forward implication needs only generation of the views.
    Neither the existence of a unit nor any selection lemma is used. -/
theorem views_from_joint (once : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x))
    (generation : (∃ x y, Q x y) → ∀ R, SameViews Q R → ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j) := by
  have sym := views_symmetry (Q:=Q)
    (fun z x o => Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x) once
  intro x k t
  apply (once x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,tz,quiet|⟨R,m,zx⟩⟩
    · exact ⟨o,d,z,zero,l,r,tz,.inl quiet⟩
    obtain ⟨T,n,sq,central⟩ := generation ⟨t,z,tz⟩ R m
    refine ⟨o,d,z,zero,l,r,tz,.inr ⟨T,n,?_⟩⟩
    intro S s i j u zi xj iu
    exact (views_square_invariant n s (central S s) zi xj iu).mp ((sq z x).mp zx)
  rintro ⟨o,d,z,zero,l,r,tz,quiet|⟨T,n,hit⟩⟩
  · exact ⟨o,d,z,zero,l,r,tz,.inl quiet⟩
  obtain ⟨u,zu⟩ := views_row (views_reverse n) z
  have ux := hit Q (views_self Q) z x u (fun _ => Iff.rfl) (fun _ => Iff.rfl) zu
  exact ⟨o,d,z,zero,l,r,tz,.inr ⟨_,views_product sym n n,u,zu,ux⟩⟩


/-- Entry return and family return characterize the same tables. -/
theorem views_criterion :
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    ((∃ x y, Q x y) → ∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)) ↔
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j)) := by
  refine ⟨fun h => views_from_joint h.1 (fun live R => (h.2 live R).mp),?_⟩
  intro ret
  have sym := (opposed_split (views_forward ret)).1
  refine ⟨?_,views_center ret⟩
  intro x k t
  apply (ret x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,tz,quiet|⟨T,n,hit⟩⟩
    · exact ⟨o,d,z,zero,l,r,tz,.inl quiet⟩
    obtain ⟨u,zu⟩ := views_row (views_reverse n) z
    have ux := hit Q (views_self Q) z x u (fun _ => Iff.rfl) (fun _ => Iff.rfl) zu
    exact ⟨o,d,z,zero,l,r,tz,.inr ⟨_,views_product sym n n,u,zu,ux⟩⟩
  rintro ⟨o,d,z,zero,l,r,tz,quiet|⟨R,m,zx⟩⟩
  · exact ⟨o,d,z,zero,l,r,tz,.inl quiet⟩
  obtain ⟨T,n,sq,central⟩ := (views_center ret ⟨t,z,tz⟩ R).mp m
  refine ⟨o,d,z,zero,l,r,tz,.inr ⟨T,n,?_⟩⟩
  intro S s i j u zi xj iu
  exact (views_square_invariant n s (central S s) zi xj iu).mp ((sq z x).mp zx)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDirectionalCross
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

/-- Expand the two evaluations at an arbitrary test. Only columns
    of the reference direction have to agree. -/
theorem directional_expand (sym : ∀ x y, Q x y → Q y x) (m : SameViews Q T)
    (read : ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
      (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :
    let H (z i : X) := ∀ a, T z a ↔ Q i a
    ∀ A B, Contact.Paired Q A B → ∀ j b c d, A x j → H e b → A b c → H c d →
      ∀ a, Contact.A Q e a → (Q j a ↔ Q d a) := by
  intro H A B p j b c d xj eb bc cd a ea
  obtain ⟨S,s,row,_⟩ := views_table sym p
  have left := views_through (y:=a) (views_product sym s m) eb
  have right := views_through (y:=a) m (row b c bc)
  exact (row x j xj a).symm.trans
    ((read S s a ea).trans (left.trans (right.trans (cd a))))


/-- Rearrange an arbitrary pair using three instances of the same
    comparison. The first changes are inverse, inverse followed by B,
    and B. This forces the uniform crossing without assuming it. -/
theorem directional_cross (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (m : Contact.Paired Q H G) (test : ∀ A B, Contact.Paired Q A B → ∀ j b c d, A x j → H e b → A b c → H c d →
      ∀ a, Contact.A Q e a → (Q j a ↔ Q d a)) :
    ∀ A B, Contact.Paired Q A B → ∀ i j u v, A e i → B x j → G i u → G u v → Q v j := by
  intro A B p i j u v ei xj iu uv
  have inv := repeat_paired.mpr (rb_shift_back (repeat_paired.mp m))
  have swap := repeat_paired.mpr (sc_swap sym (repeat_paired.mp p))
  have both := repeat_paired.mpr (sc_join (repeat_paired.mp inv) (repeat_paired.mp swap))
  obtain ⟨h,eh⟩ := m.1.1 e
  obtain ⟨r,rx⟩ := m.1.2.1 x
  obtain ⟨b,eb⟩ := p.2.1.1 e
  obtain ⟨c,bc⟩ := m.1.1 b
  obtain ⟨n,rn⟩ := p.2.1.1 r
  obtain ⟨w,wu⟩ := p.1.2.1 u
  obtain ⟨l,hl⟩ := p.2.1.1 h
  obtain ⟨d,ld⟩ := m.1.1 l
  have eu := (m.2.1.2.2 iu e).mp ((p.1.2.2 ei e).mp (.inl (fun _ => Iff.rfl)))
  have ev := (m.2.1.2.2 uv e).mp eu
  have ew := (p.1.2.2 wu e).mpr eu
  have cu := (m.2.2 bc iu).mp ((swap.2.2 eb ei).mp ee)
  have nu := (test _ _ both n h b c ⟨r,rx,rn⟩ eh ⟨e,eh,eb⟩ bc u eu).mpr cu
  have rw := (swap.2.2 rn wu).mpr nu
  have hw := (test _ _ inv r h e h rx eh eh eh w ew).mp rw
  have dv := (m.2.2 ld uv).mp ((swap.2.2 hl wu).mp hw)
  exact sym _ _ ((test _ _ swap j h l d xj eh hl ld v ev).mpr dv)


/-- Reproduction on the diagonal supplies the two cases of every
    unit reading. The zero case is tested only with the identity. -/
theorem directional_units (sym : ∀ x y, Q x y → Q y x) (read : ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :
    ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j := by
  intro e x ee
  obtain ⟨T,m|zero,test⟩ := read e x ee
  · have p := views_paired sym m
    exact .inr ⟨_,_,repeat_paired.mpr (sc_swap sym (repeat_paired.mp p)),
      directional_cross sym ee p (directional_expand sym m test)⟩
  refine .inl ?_
  intro a ea xa
  obtain ⟨i,_,j,_,ja⟩ := (test Q (views_self Q) a ea).mp xa
  exact zero j a ja

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDirectionalForward
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

/-- Only the bare contact equation is used to cover a live row by
    a unit. Its own test on that direction cannot be silent. -/
theorem directional_reach (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j) (kt : Q k t) :
    ∃ e, Q e e ∧ ∃ H G, Contact.Paired Q H G ∧ H e k := by
  obtain ⟨e,f,i,ee,ek,fi,off⟩ := bare_cover bare kt
  have active : ¬ (∀ a, Contact.A Q e a → ¬ Q k a) :=
    bare_active bare ee fi off (k:=e) (fun quiet => quiet e (.inl am_refl) ee) ek kt
  obtain ⟨H,G,m,hit⟩ := (read e k ee).resolve_left active
  obtain ⟨u,eu⟩ := m.1.1 e
  obtain ⟨v,uv⟩ := m.1.1 u
  have vk := hit Eq Eq (repeat_paired.mpr (sc_refl Q)) e k u v rfl rfl eu uv
  have sq := repeat_paired.mpr (sc_join (repeat_paired.mp m) (repeat_paired.mp m))
  have raw : RawRead Q e e k k := ⟨ek,raw_self,.inr ⟨_,_,v,sq,⟨u,eu,uv⟩,vk⟩⟩
  exact ⟨e,ee,(axisread_image (bare_symmetric bare) ee raw).resolve_left (fun z => z t kt)⟩


/-- Transport a directional reading to every live row. Neither the
    local test nor a square equation on the family is supplied. -/
theorem directional_forward (h : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v) := by
  have sym := bare_symmetric h.1
  have read := directional_units sym h.2
  apply active_forward
  intro x k t
  constructor
  · intro kt
    obtain ⟨o,d,_,zero,l,_⟩ := (h.1 x k t).mp kt
    refine ⟨o,d,k,zero,l,active_rev l,sym _ _ kt,?_⟩
    obtain ⟨e,ee,_,_,p,ek'⟩ := directional_reach h.1 read kt
    obtain ⟨y,yx⟩ := p.2.1.2.1 x
    rcases read e y ee with miss|⟨H,G,m,hit⟩
    · left
      intro a ka
      obtain ⟨b,ba⟩ := p.1.2.1 a
      have ea := local_incidence ((p.1.2.2 ek' a).mpr (local_incidence ka))
      have eb := (p.1.2.2 ba e).mpr ea
      exact ⟨fun xa => (miss b eb (sym _ _ ((p.2.2 ba yx).mpr (sym _ _ xa)))).elim,
        fun oa => (zero a oa).elim⟩
    refine .inr ⟨H,G,m,?_⟩
    intro A B q i j u v ki xj iu vj
    have r := repeat_paired.mpr (sc_join (repeat_paired.mp p) (repeat_paired.mp q))
    exact (opposed_twice m).mpr
      (fun a b ia ab => hit _ _ r i j a b ⟨k,ek',ki⟩ ⟨x,yx,xj⟩ ia ab) u v iu vj
  rintro ⟨o,d,z,zero,l,r,tz,_⟩
  exact (h.1 x k t).mpr ⟨o,d,z,zero,l,r,tz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDirectionalReverse
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

/-- On a reproduced table, a common comparison on both sides
    of every test reads the point reached by applying it twice. -/
theorem directional_double (old : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v))
    (m : SameViews Q T) (eb : ∀ t, T e t ↔ Q b t) (by' : ∀ t, T b t ↔ Q y t)
    (s : SameViews Q S) (a : X) :
    ReadThrough Q T (ReadThrough Q S T) e a ↔ S y a := by
  have sym := (opposed_split old).1
  have comm := (views_commute_iff m s).mpr
    (fun _ _ _ _ => views_invariant (views_equivalent.mpr old) m s)
  exact (views_through (views_product sym s m) eb).trans
    ((comm b a).symm.trans (views_through s by'))


/-- Reading an ordinary contact back needs only the links. -/
theorem directional_bare (old : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z := by
  obtain ⟨sym,ret,_⟩ := opposed_split old
  have link := active_links (active_normal (PairLink Q) recenter_rev recenter_join old)
  intro x k t
  apply (ret x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,zt⟩
    exact ⟨o,d,z,zero,active_of_link l,active_of_link r,sym _ _ zt⟩
  rintro ⟨o,d,z,zero,l,r,tz⟩
  exact ⟨o,d,z,zero,(link _ _ _ _).mp l,(link _ _ _ _).mp r,sym _ _ tz⟩


theorem directional_back (old : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a) := by
  obtain ⟨sym,_,read⟩ := opposed_split old
  intro e x ee
  rcases read e x ee with quiet|⟨H,G,p,hit⟩
  · refine ⟨fun _ _ => False,.inr (fun _ _ h => h),?_⟩
    intro S s a ea
    have q := views_paired sym s
    obtain ⟨b,ba⟩ := q.2.1.2.1 a
    exact ⟨fun xa => (quiet b ((q.2.1.2.2 ba e).mpr ea) ((ba x).mpr xa)).elim,
      fun ⟨_,_,_,_,bad⟩ => bad.elim⟩
  have swap := repeat_paired.mpr (sc_swap sym (repeat_paired.mp p))
  obtain ⟨T,m,row,_⟩ := views_table sym swap
  obtain ⟨b,eb⟩ := p.2.1.1 e
  obtain ⟨y,by'⟩ := p.2.1.1 b
  obtain ⟨c,ec⟩ := p.1.1 e
  obtain ⟨d,cd⟩ := p.1.1 c
  have dx := hit Eq Eq (repeat_paired.mpr (sc_refl Q)) e x c d rfl rfl ec cd
  have dy := (p.2.2 cd by').mp ((p.2.2 ec eb).mp ee)
  have agree := (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ dx) (sym _ _ dy))
  refine ⟨T,.inl m,?_⟩
  intro S s a ea
  have q := views_paired sym s
  obtain ⟨j,ja⟩ := q.2.1.2.1 a
  have ej := (q.2.1.2.2 ja e).mpr ea
  have dj := local_incidence ((p.1.2.2 cd j).mp ((p.1.2.2 ec j).mp (local_incidence ej)))
  exact (ja x).symm.trans ((agree j dj).trans ((ja y).trans
    (directional_double old m (row e b eb) (row b y by') s a).symm))


theorem directional_iff :
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ↔
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :=
  ⟨directional_forward,fun old => ⟨directional_bare old,directional_back old⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDirectionalClosure
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

/-- The previous local alternative and the whole commuting-square
    equality are now conclusions. -/
theorem directional_derived (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) := by
  obtain ⟨once,full⟩ := views_criterion.mpr (views_equivalent.mpr (directional_forward given.2))
  exact ⟨given.1,once,full given.1⟩


theorem directional_from_views (h : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :=
  ⟨h.1,directional_iff.mpr (views_equivalent.mp (views_criterion.mp ⟨h.2.1,fun _ => h.2.2⟩))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHViewsSelection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f : X}
variable {K L : X → X → X → Prop}

/-- Inverses are obtained by interchanging the two tables in
    the output match. Neither unique point names nor choice is needed. -/
theorem views_inverse (sym : ∀ a b, Q a b → Q b a) (r : SameViews Q R) :
    ∃ S, SameViews Q S ∧
      (∀ x y, ReadThrough Q R S x y ↔ Q x y) ∧
      (∀ x y, ReadThrough Q S R x y ↔ Q x y) := by
  have p := views_paired sym r
  have inv := repeat_paired.mpr (rb_shift_back (repeat_paired.mp p))
  obtain ⟨S,s,row,_⟩ := views_table sym inv
  refine ⟨S,s,?_,?_⟩
  · intro x y
    obtain ⟨i,xi⟩ := p.1.1 x
    exact (views_through s xi).trans (row i x xi y)
  intro x y
  obtain ⟨i,ix⟩ := p.1.2.1 x
  exact (views_through r (row x i ix)).trans (ix y)


/-- The value of a cell is its answer in every table with the same views. -/
theorem views_match (sym : ∀ a b, Q a b → Q b a) :
    Contact.Match Q x y u v ↔ ∀ R, SameViews Q R → (R x y ↔ R u v) := by
  constructor
  · intro h R m
    have p := views_paired sym m
    obtain ⟨i,xi⟩ := p.1.1 x
    obtain ⟨j,uj⟩ := p.1.1 u
    exact (xi y).trans ((h _ _ p i j xi uj).trans (uj v).symm)
  intro h H G p i j xi uj
  obtain ⟨R,m,row,_⟩ := views_table sym p
  exact (row x i xi y).symm.trans ((h R m).trans (row u j uj v))


theorem views_multiply (sym : ∀ a b, Q a b → Q b a) :
    (∃ H G, Contact.Paired Q H G ∧ H e u ∧ H x y) ↔
    (∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q u t) ∧ (∀ t, R x t ↔ Q y t)) := by
  constructor
  · rintro ⟨_,_,p,eu,xy⟩
    obtain ⟨R,m,row,_⟩ := views_table sym p
    exact ⟨R,m,row e u eu,row x y xy⟩
  rintro ⟨_,m,eu,xy⟩
  exact ⟨_,_,views_paired sym m,eu,xy⟩


/-- Recover both equalities directly from a normalized solution,
    separately from the proof which starts at those equalities. -/
theorem views_recover (s : rax_solution Q e K L) (ee : Q e e) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) := by
  have old := opposed_all (axisread_criterion.mp ⟨e,K,L,ee,s⟩).2
  obtain ⟨once,center⟩ := views_criterion.mpr (views_equivalent.mpr old)
  exact ⟨⟨e,e,ee⟩,once,center ⟨e,e,ee⟩⟩


/-- One cubic selects both graphs. The formula and the input use
    only the table, its directions, its views and the joint readings. -/
theorem views_select (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, value x y z ∧ S z e a
    let B (x y b : X) := ∃ z t o, value x y z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    ((∀ x y z, hs_dual C x y z ↔ B x y z) ∧ (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  have old := views_forward (views_from_joint given.2.1 (fun _ R => (given.2.2 R).mp))
  have sym := (opposed_split old).1
  have link := active_links (active_normal (PairLink Q) recenter_rev recenter_join old)
  obtain ⟨mark,all⟩ := opposed_select ⟨given.1,old⟩
  refine ⟨mark,?_⟩
  intro e ee add mul value S C B
  obtain ⟨⟨_,solve,observe,_⟩,_,⟨o,b,c,zero,eb,bc,powers⟩,_⟩ := all e ee
  let A₀ (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
  let M₀ (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
    ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
  let S₀ (z b a : X) := ∃ c d r, A₀ e z c ∧ M₀ c c d ∧ M₀ c d r ∧ M₀ r b a
  have sums (a x y : X) : A₀ a x y ↔ add a x y :=
    exists_congr (fun w => and_congr Iff.rfl (link w a x y).symm)
  have products (a x y : X) : M₀ a x y ↔ mul a x y :=
    or_congr Iff.rfl (views_multiply sym)
  have cubic (z b a : X) : S₀ z b a ↔ S z b a :=
    exists_congr (fun c => exists_congr (fun d => exists_congr (fun r =>
      and_congr (sums e z c) (and_congr (products c c d)
        (and_congr (products c d r) (products r b a))))))
  have cell (x y z : X) : (Contact.A Q e z ∧ Contact.Match Q y x e z) ↔ value x y z :=
    and_congr Iff.rfl (views_match sym)
  have pairs (K L : X → X → X → Prop) :
      rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b) := by
    apply (solve K L).trans
    have compact (x y a : X) :
        (∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S₀ z e a) ↔ C x y a := by
      refine exists_congr ?_
      intro z
      exact ⟨fun ⟨d,m,s⟩ => ⟨(cell x y z).mp ⟨d,m⟩,(cubic _ _ _).mp s⟩,
        fun ⟨v,s⟩ => ⟨v.1,(views_match sym).mpr v.2,(cubic _ _ _).mpr s⟩⟩
    have partner (x y b : X) :
        (∃ z t w, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q w ∧
          A₀ z t w ∧ (S₀ t b e ∨ (S₀ t e w ∧ Origin Q b))) ↔ B x y b := by
      refine exists_congr (fun z => exists_congr (fun t => exists_congr (fun w => ?_)))
      have rest := and_congr (Iff.rfl (a:=Origin Q w)) (and_congr (sums z t w)
        (or_congr (cubic t b e) (and_congr (cubic t e w) (Iff.rfl (a:=Origin Q b)))))
      exact ⟨fun ⟨d,m,r⟩ => ⟨(cell x y z).mp ⟨d,m⟩,rest.mp r⟩,
        fun ⟨v,r⟩ => ⟨v.1,(views_match sym).mpr v.2,rest.mpr r⟩⟩
    exact ⟨fun ⟨h,g⟩ => ⟨fun x y a => (h x y a).trans (compact x y a),
      fun x y a => (g x y a).trans (partner x y a)⟩,
      fun ⟨h,g⟩ => ⟨fun x y a => (h x y a).trans (compact x y a).symm,
      fun x y a => (g x y a).trans (partner x y a).symm⟩⟩
  have sol := (pairs C B).mpr ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  exact ⟨sol,pairs,fun K L => (observe K L).trans ((solve K L).symm.trans (pairs K L)),
    hs_group_duality sol,unitrow_readback sol ee,
    ⟨o,b,c,zero,(sums _ _ _).mp eb,(sums _ _ _).mp bc,powers⟩,
    (hs_member_rule sol _).mp ⟨views_recover sol ee,hs_member_rule sol⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDirectionalSelection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable {K L : X → X → X → Prop}

theorem directional_recover (s : rax_solution Q e K L) (ee : Q e e) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :=
  directional_from_views (views_recover s ee)


/-- One equation gives both graphs. The last conjunct records the
    same starting statement, including the rule for recording it. -/
theorem directional_select (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, value x y z ∧ S z e a
    let B (x y b : X) := ∃ z t o, value x y z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    ((∀ x y z, hs_dual C x y z ↔ B x y z) ∧ (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨mark,all⟩ := views_select (directional_derived given)
  refine ⟨mark,?_⟩
  intro e ee add mul value S C B
  obtain ⟨sol,unique,obs,dual,back,powers,_⟩ := all e ee
  exact ⟨sol,unique,obs,dual,back,powers,
    (hs_member_rule sol _).mp ⟨directional_recover sol ee,hs_member_rule sol⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHOverlapColumn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

/-- On a single direction two rows of admissible tables agree on
    every column if they share even one contact, wherever it lies. -/
theorem overlap_equal (sym : ∀ x y, Q x y → Q y x)
    (s : SameViews Q S) (r : SameViews Q R) (ex : Contact.A Q e x)
    (xa : S x a) (ea : R e a) : ∀ b, S x b ↔ R e b := by
  have p := views_paired sym s
  have q := views_paired sym r
  obtain ⟨i,xi⟩ := p.1.1 x
  obtain ⟨j,ej⟩ := q.1.1 e
  have ei := (p.1.2.2 xi e).mp ex
  have ij := (q.1.2.2 ej i).mp (local_incidence ei)
  have row := ge_touch (frame_direction.mp ij) ((xi a).mp xa) ((ej a).mp ea)
  exact fun b => (xi b).trans ((row b).trans (ej b).symm)


/-- An admissible table has a positive entry on the unit's direction. -/
theorem overlap_hit (sym : ∀ x y, Q x y → Q y x) (ee : Q e e) (r : SameViews Q R) :
    ∃ a, Contact.A Q e a ∧ R e a := by
  have p := views_paired sym r
  obtain ⟨a,ea⟩ := p.2.1.1 e
  exact ⟨a,(p.2.1.2.2 ea e).mp (.inl am_refl),(ea e).mp ee⟩


theorem overlap_full (sym : ∀ x y, Q x y → Q y x) (ex : Contact.A Q e x)
    (t : SameViews Q T) (all : ∀ S, SameViews Q S →
      ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (s : SameViews Q S) : ∀ b, S x b ↔ ReadThrough Q T (ReadThrough Q S T) e b := by
  obtain ⟨a,xa,ea⟩ := all S s
  exact overlap_equal sym s (views_product sym t (views_product sym s t)) ex xa ea


/-- The first comparison alone moves the reference to the given row
    in two applications, up to equality of complete rows. -/
theorem overlap_move (sym : ∀ x y, Q x y → Q y x) (ex : Contact.A Q e x)
    (t : SameViews Q T)
    (hit : ∃ a, Q x a ∧ ReadThrough Q T (ReadThrough Q Q T) e a) :
    ∃ H G, Contact.Paired Q H G ∧ H e x := by
  obtain ⟨a,xa,ea⟩ := hit
  have u := views_product sym t (views_product sym (views_self Q) t)
  have row := overlap_equal sym (views_self Q) u ex xa ea
  exact ⟨_,_,views_paired sym u,fun b => (row b).symm⟩


/-- The original direction rule supplies overlap even without a
    decision about which points have contacts. -/
theorem overlap_back (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) (read : ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :
    ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro e x ee ex
  have sym := bare_symmetric bare
  obtain ⟨T,t|zero,test⟩ := read e x ee
  · refine .inr ⟨T,t,?_⟩
    intro S s
    obtain ⟨a,ea,hit⟩ := overlap_hit sym ee (views_product sym t (views_product sym s t))
    exact ⟨a,(test S s a ea).mpr hit,hit⟩
  left
  have quiet : ∀ b, Contact.A Q e b → ¬ Q x b := by
    intro b eb xb
    obtain ⟨_,_,j,_,jb⟩ := (test Q (views_self Q) b eb).mp xb
    exact zero j b jb
  intro a xa
  obtain ⟨E,f,i,EE,Ee,fi,off⟩ := bare_cover bare ee
  obtain ⟨U,u|blank,all⟩ := read E e EE
  · have v := views_product sym u (views_product sym (views_self Q) u)
    have hit := overlap_hit sym EE v
    obtain ⟨b,Eb,bhit⟩ := hit
    obtain ⟨_,_,p,move⟩ := overlap_move sym Ee u ⟨b,(all Q (views_self Q) b Eb).mpr bhit,bhit⟩
    have Ex := local_incidence ((p.1.2.2 move x).mpr (local_incidence ex))
    exact bare_active bare EE fi off (k:=e) (fun h => h e Ee ee) Ex xa quiet
  obtain ⟨_,_,j,_,je⟩ := (all Q (views_self Q) e Ee).mp ee
  exact blank j e je

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHOverlapSupport
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)

include axis in
theorem overlap_populated : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a :=
  fun e x t ee ex xt => (axis e x ee ex).resolve_left (fun z => z t xt)


theorem overlap_reach (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) (sym : ∀ x y, Q x y → Q y x)
    (ee : Q e e) (ex : Contact.A Q e x) (xt : Q x t) :
    ∃ H G, Contact.Paired Q H G ∧ H e x := by
  obtain ⟨_,m,all⟩ := axis e x t ee ex xt
  exact overlap_move sym ex m (all Q (views_self Q))


include axis in
theorem overlap_axis_decide (ee : Q e e) (ex : Contact.A Q e x) : Origin Q x ∨ ∃ t, Q x t := by
  rcases axis e x ee ex with z|⟨T,_,all⟩
  · exact .inl z
  obtain ⟨t,xt,_⟩ := all Q (views_self Q)
  exact .inr ⟨t,xt⟩


include bare axis in
theorem overlap_cover (xt : Q x t) :
    ∃ e, Q e e ∧ ∀ a, Contact.A Q e a ↔ Contact.A Q x a := by
  obtain ⟨e,_,_,ee,ex,_⟩ := bare_cover bare xt
  obtain ⟨_,_,p,m⟩ := overlap_reach (overlap_populated axis) (bare_symmetric bare) ee ex xt
  exact ⟨e,ee,fun a => ⟨fun ea => local_incidence ((p.1.2.2 m a).mp (local_incidence ea)),
    fun xa => local_incidence ((p.1.2.2 m a).mpr (local_incidence xa))⟩⟩

variable (units : ∀ e f, Q e e → Q f f →
      (∀ a, Contact.A Q e a → ¬ Q f a) ∨ ∃ a, Contact.A Q e a ∧ Q f a)

include bare axis units in
/-- Only an incidence decision is required between two units.
    The comparison with any other live row follows by transport. -/
theorem overlap_support (xt : Q x t) (ki : Q k i) :
    (∀ a, Contact.A Q k a → ¬ Q x a) ∨ ∃ a, Contact.A Q k a ∧ Q x a := by
  obtain ⟨e,ee,dir⟩ := overlap_cover bare axis ki
  obtain ⟨g,_,_,gg,gx,_⟩ := bare_cover bare xt
  obtain ⟨_,_,p,m⟩ := overlap_reach (overlap_populated axis) (bare_symmetric bare) gg gx xt
  rcases units e g ee gg with quiet|⟨a,ea,ga⟩
  · left
    intro b kb xb
    obtain ⟨a,ab⟩ := p.2.1.2.1 b
    exact quiet a ((p.2.1.2.2 ab e).mpr ((dir b).mpr kb)) ((p.2.2 m ab).mpr xb)
  obtain ⟨b,ab⟩ := p.2.1.1 a
  exact .inr ⟨b,(dir b).mp ((p.2.1.2.2 ab e).mp ea),(p.2.2 m ab).mp ga⟩


include bare axis units in
/-- The projection equation carries the decision from the target
    axis back to the original pair. No decision for an arbitrary
    row, or for the existence of a nonblank table, is needed. -/
theorem overlap_decide (ee : Q e e) (x : X) : Origin Q x ∨ ∃ t, Q x t := by
  obtain ⟨o,d,_,zero,link,_⟩ := (bare x e e).mp ee
  let B := fun r s => Q s s → Origin Q r ∨ ∃ t, Q r t
  have same : B x e ↔ B d o := by
    apply link
    intro g gg f i fi off k r s a b active rs ga _ ra _
    refine ⟨fun _ _ => overlap_axis_decide axis gg ga,?_⟩
    intro _ ss
    rcases overlap_support bare axis units ss fi with quiet|⟨t,ft,st⟩
    · have go : Contact.Agree Q f o r := fun t ft =>
        ⟨fun ot => (zero t ot).elim,fun rt => (quiet t ft ((rs t ft).mp rt)).elim⟩
      have origin : Contact.A Q g o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
      have row := bare_project bare gg fi off active go origin ga ra
      rcases overlap_axis_decide axis gg ga with z|⟨t,at'⟩
      · exact .inl (fun t rt => z t ((row t).mp rt))
      exact .inr ⟨t,(row t).mpr at'⟩
    exact .inr ⟨t,(rs t ft).mpr st⟩
  exact same.mpr (fun oo => (zero o oo).elim) ee


include bare axis units in
theorem overlap_support_all (ee : Q e e) (x : X) :
    (∀ a, Contact.A Q e a → ¬ Q x a) ∨ ∃ a, Contact.A Q e a ∧ Q x a := by
  rcases overlap_decide bare axis units ee x with z|⟨t,xt⟩
  · exact .inl (fun a _ => z a)
  exact overlap_support bare axis units xt ee

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHOverlapExchange
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable {P : X → X → Prop}
variable (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include axis

/-- A motion which sends the reference to a contact of x can
    serve at every simultaneous image. The same witness works
    for all relabellings. -/
theorem overlap_uniform (kk : Q k k)
    (p : Contact.Paired Q H G) (kb : H k b) (kx : G k x) (bx : Q b x)
    (sym : ∀ x y, Q x y → Q y x) :
    ∃ P R, Contact.Paired Q P R ∧
    ∀ A B, Contact.Paired Q A B → ∀ i u v, A k i → A b u → P i v → Contact.Row Q u v := by
  have ax := (p.2.1.2.2 kx k).mp (.inl am_refl)
  obtain ⟨T,t,read⟩ := axis k x b kk ax (sym _ _ bx)
  have pairT := views_paired sym t
  have m := repeat_paired.mpr (sc_swap sym (repeat_paired.mp pairT))
  have hit := directional_cross sym kk pairT (directional_expand sym t
    (x:=x) (e:=k) (fun _ s a _ => overlap_full sym ax t read s a))
  have pair := repeat_paired.mpr (sc_join (repeat_paired.mp m) (repeat_paired.mp m))
  refine ⟨_,_,pair,?_⟩
  rintro A B q i u v ki bu ⟨w,iw,wv⟩
  obtain ⟨j,xj⟩ := q.2.1.1 x
  have ku := (q.1.2.2 bu k).mp ((p.1.2.2 kb k).mp (.inl am_refl))
  have uv := (m.1.2.2 wv u).mp ((m.1.2.2 iw u).mp
    ((q.1.2.2 ki u).mp (local_incidence ku)))
  exact ge_touch (frame_direction.mp uv) ((q.2.2 bu xj).mp bx) (hit A B q i j w v ki xj iw wv)


/-- Changes agreeing on the reference have equal rows at every
    point reached from the reference. -/
theorem overlap_pin (sym : ∀ x y, Q x y → Q y x)
    (kk : Q k k) (p : Contact.Paired Q H G) (kb : H k b)
    (q : Contact.Paired Q A B) (r : Contact.Paired Q P R)
    (ki : A k i) (kj : P k j) (bu : A b u) (bv : P b v) (ij : Contact.Row Q i j) :
    Contact.Row Q u v := by
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨_,_,m,all⟩ := overlap_uniform axis kk p kb kx ((p.2.2 kb kx).mp kk) sym
  obtain ⟨a,ia⟩ := m.1.1 i
  obtain ⟨c,jc⟩ := m.1.1 j
  exact am_trans (all _ _ q _ _ _ ki bu ia)
    (am_trans (contactlaw_image m ij ia jc) (am_rev (all _ _ r _ _ _ kj bv jc)))


/-- Uniform positive contact forces the two orders to agree at k.
    The proof uses neither a prescribed group nor full cell agreement. -/
theorem overlap_exchange (sym : ∀ x y, Q x y → Q y x)
    (kk : Q k k) (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (kb : H k b) (ki : A k i) (bu : A b u) (iv : H i v) : Contact.Row Q u v := by
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨_,_,m,all⟩ := overlap_uniform axis kk p kb kx ((p.2.2 kb kx).mp kk) sym
  obtain ⟨a,ka⟩ := m.1.1 k
  obtain ⟨c,ic⟩ := m.1.1 i
  have ba := all Eq Eq (repeat_paired.mpr (sc_refl Q)) k b a rfl rfl ka
  exact am_trans (all _ _ q _ _ _ ki bu ic)
    (overlap_pin axis sym kk q ki m p ka kb ic iv (am_rev ba))


/-- Transport exchange at a reference to every live point.
    The test of two distinct units has not been used. -/
theorem overlap_live_exchange (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (xt : Q x t) (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (xb : H x b) (xi : A x i) (bu : A b u) (iv : H i v) : Contact.Row Q u v := by
  have sym := bare_symmetric bare
  obtain ⟨e,_,_,ee,ex,_⟩ := bare_cover bare xt
  obtain ⟨_,_,r,h⟩ := overlap_reach axis sym ee ex xt
  obtain ⟨d,ed⟩ := p.1.1 e
  obtain ⟨l,dl⟩ := r.1.1 d
  obtain ⟨m,lm⟩ := q.1.1 l
  have bl := overlap_exchange axis sym ee p r ed h dl xb
  have other := repeat_paired.mpr (sc_join (repeat_paired.mp r) (repeat_paired.mp q))
  have mv := overlap_exchange axis sym ee p other ed ⟨x,h,xi⟩ ⟨l,dl,lm⟩ iv
  exact am_trans (contactlaw_image q (am_rev bl) bu lm) mv


/-- Exchange everywhere. A positive answer in either order supplies
    its own live input, so no row classification is needed. -/
theorem overlap_commute (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (r : SameViews Q R) (s : SameViews Q S) (x y : X) :
    ReadThrough Q R S x y ↔ ReadThrough Q S R x y := by
  have sym := bare_symmetric bare
  have p := views_paired sym r
  have q := views_paired sym s
  obtain ⟨b,xb⟩ := p.1.1 x
  obtain ⟨i,xi⟩ := q.1.1 x
  obtain ⟨u,bu⟩ := q.1.1 b
  obtain ⟨v,iv⟩ := p.1.1 i
  have left := (views_through (y:=y) s xb).trans (bu y)
  have right := (views_through (y:=y) r xi).trans (iv y)
  refine left.trans (Iff.trans ?_ right.symm)
  constructor
  · intro uy
    obtain ⟨j,jy⟩ := q.2.1.2.1 y
    obtain ⟨a,aj⟩ := p.2.1.2.1 j
    have xa := (p.2.2 xb aj).mpr ((q.2.2 bu jy).mpr uy)
    exact (overlap_live_exchange axis bare xa p q xb xi bu iv y).mp uy
  intro vy
  obtain ⟨j,jy⟩ := p.2.1.2.1 y
  obtain ⟨a,aj⟩ := q.2.1.2.1 j
  have xa := (q.2.2 xi aj).mpr ((p.2.2 iv jy).mpr vy)
  exact (overlap_live_exchange axis bare xa p q xb xi bu iv y).mpr vy

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHOverlapRead
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

/-- A live hit on this direction determines a row of the direction.
    All tests of the original point and that row agree there. -/
theorem overlap_represent (sym : ∀ x y, Q x y → Q y x)
    (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (ea : Contact.A Q e a) (xa : Q x a) :
    ∃ y, Contact.A Q e y ∧ Q y a ∧
      ∀ S, SameViews Q S → ∀ b, Contact.A Q e b → (S x b ↔ S y b) := by
  obtain ⟨_,_,p,u⟩ := overlap_reach axis sym ee ea (sym _ _ xa)
  obtain ⟨y,ey⟩ := p.2.1.1 e
  have ya := sym _ _ ((p.2.2 u ey).mp ee)
  refine ⟨y,(p.2.1.2.2 ey e).mp (.inl am_refl),ya,?_⟩
  intro S s b eb
  have q := views_paired sym s
  obtain ⟨j,jb⟩ := q.2.1.2.1 b
  have ej := (q.2.1.2.2 jb e).mpr eb
  have aj := local_incidence ((p.1.2.2 u j).mp (local_incidence ej))
  have agree := (frame_directional sym).mpr (rb_shift_meet sym xa ya)
  exact (jb x).symm.trans ((agree j aj).trans (jb y))


/-- The column in the positive overlap may vary with the test.
    One table T works for the entire family. -/
theorem overlap_read (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (units : ∀ e f, Q e e → Q f f →
      (∀ a, Contact.A Q e a → ¬ Q f a) ∨ ∃ a, Contact.A Q e a ∧ Q f a) :
    ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a) := by
  have sym := bare_symmetric bare
  intro e x ee
  rcases overlap_support_all bare axis units ee x with quiet|⟨a,ea,xa⟩
  · refine ⟨fun _ _ => False,.inr (fun _ _ h => h),?_⟩
    intro S s b eb
    have q := views_paired sym s
    obtain ⟨j,jb⟩ := q.2.1.2.1 b
    exact ⟨fun xb => (quiet j ((q.2.1.2.2 jb e).mpr eb) ((jb x).mpr xb)).elim,
      fun ⟨_,_,_,_,bad⟩ => bad.elim⟩
  obtain ⟨y,ey,ya,all⟩ := overlap_represent sym (overlap_populated axis) ee ea xa
  obtain ⟨T,t,hit⟩ := (axis e y ee ey).resolve_left (fun z => z a ya)
  exact ⟨T,.inl t,fun S s b eb =>
    (all S s b eb).trans (overlap_full sym ey t hit s b)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHOverlapEntry
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

/-- A repeated evaluation transports the comparison through the
    square of T. This requires only the test on populated axis rows. -/
theorem overlap_square (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (t : SameViews Q T) (s : SameViews Q S) (e a : X) :
    ReadThrough Q T (ReadThrough Q S T) e a ↔ ReadThrough Q (ReadThrough Q T T) S e a := by
  have sym := bare_symmetric bare
  obtain ⟨i,ei⟩ := views_row (views_reverse t) e
  exact (views_through (views_product sym s t) ei).trans
    ((overlap_commute axis bare s t i a).trans
      ((views_through (views_product sym t s) ei).symm.trans
        (views_associate t t s sym e a).symm))


/-- One and the same initial contact makes T work for every comparison.
    Off the reference direction both the calibration and the requested
    reading must use columns of that direction. -/
theorem overlap_seed (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (t : SameViews Q T) (xb : Q x b) (hit : ReadThrough Q T T e b)
    (s : SameViews Q S) (whereAt : Contact.A Q e x ∨ (Contact.A Q e b ∧ Contact.A Q e a)) :
    S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a := by
  have sym := bare_symmetric bare
  have u := views_product sym t t
  have p := views_paired sym u
  obtain ⟨y,ey⟩ := p.1.1 e
  have along := (p.1.2.2 ey e).mp (.inl am_refl)
  have yb := (ey b).mp hit
  refine Iff.trans ?_ ((views_through s ey).symm.trans (overlap_square bare axis t s e a).symm)
  rcases whereAt with ex|⟨eb,ea⟩
  · have row := overlap_equal sym (views_self Q) u ex xb hit
    exact views_equal s (x:=x) (y:=y) (fun j => (row j).trans (ey j)) a
  obtain ⟨z,ez,zb,matchAll⟩ := overlap_represent sym axis ee eb xb
  have yz := (p.1.2.2 ey z).mp (local_incidence ez)
  have row := ge_touch (frame_direction.mp yz) zb yb
  exact (matchAll S s a ea).trans (views_equal s row a)


/-- No intermediate table is prescribed. A positive entry alone
    supplies a repeatable table. In particular this also handles an
    input with no known decision procedure for having a contact. -/
theorem overlap_entry (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :
    ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a := by
  have sym := bare_symmetric bare
  intro e x ee ex S s a
  constructor
  · intro xa
    obtain ⟨b,ba⟩ := (views_paired sym s).2.1.2.1 a
    have xb := (ba x).mpr xa
    obtain ⟨T,t,all⟩ := axis e x b ee ex xb
    have u := overlap_full sym ex t all (views_self Q) b
    have hit := (views_right_unit (views_product sym t t) e b).mp
      ((overlap_square bare axis t (views_self Q) e b).mp (u.mp xb))
    exact ⟨T,b,t,xb,hit,(overlap_full sym ex t all s a).mp xa⟩
  rintro ⟨T,b,t,xb,hit,v⟩
  exact (overlap_seed bare axis ee t xb hit s (.inl ex)).mpr v


/-- Recover a uniform witness from the entry equation at a single
    known contact of Q. The column witnessing overlap may vary. -/
theorem overlap_uniform_of_entry (sym : ∀ x y, Q x y → Q y x)
    (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a) :
    ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro e x t ee ex xt
  obtain ⟨T,b,m,xb,hit,_⟩ := (ret e x ee ex Q (views_self Q) t).mp xt
  refine ⟨T,m,?_⟩
  intro S s
  obtain ⟨a,_,ea⟩ := overlap_hit sym ee (views_product sym m (views_product sym s m))
  exact ⟨a,(ret e x ee ex S s a).mpr ⟨T,b,m,xb,hit,ea⟩,ea⟩


/-- Exact return of all entries along the observed direction, even
    at an arbitrary input whose row is not known to be populated. -/
theorem overlap_propagate (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (s : SameViews Q S) (ea : Contact.A Q e a) :
    S x a ↔ ∃ T b, SameViews Q T ∧ Contact.A Q e b ∧ Q x b ∧
      ReadThrough Q T T e b ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  have sym := bare_symmetric bare
  have axis := overlap_uniform_of_entry sym ret
  constructor
  · intro xa
    have p := views_paired sym s
    obtain ⟨b,ba⟩ := p.2.1.2.1 a
    have xb := (ba x).mpr xa
    have eb := (p.2.1.2.2 ba e).mpr ea
    obtain ⟨y,ey,yb,all⟩ := overlap_represent sym axis ee eb xb
    obtain ⟨T,t,test⟩ := axis e y b ee ey yb
    have positive := (overlap_full sym ey t test (views_self Q) b).mp yb
    have hit := (views_right_unit (views_product sym t t) e b).mp
      ((overlap_square bare axis t (views_self Q) e b).mp positive)
    exact ⟨T,b,t,eb,xb,hit,(overlap_full sym ey t test s a).mp ((all S s a ea).mp xa)⟩
  rintro ⟨T,b,t,eb,xb,hit,result⟩
  exact (overlap_seed bare axis ee t xb hit s (.inr ⟨eb,ea⟩)).mpr result

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHOverlapLocal
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

/-- A positive overlap for two units is only used at the original table. -/
theorem overlap_unit_test (test : ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :
    ∀ e f, Q e e → Q f f →
      (∀ a, Contact.A Q e a → ¬ Q f a) ∨ ∃ a, Contact.A Q e a ∧ Q f a := by
  intro e f ee ff
  rcases test e f ee (.inr ff) with quiet|⟨_,_,all⟩
  · exact .inl quiet
  obtain ⟨a,ea,fa,_⟩ := all Q (views_self Q)
  exact .inr ⟨a,ea,fa⟩


/-- On an axis the silent alternative means that the point is blank.
    We prove this before recovering the directional evaluation. -/
theorem overlap_axis_test (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (test : ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :
    ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro e x ee ex
  rcases test e x ee (.inl ex) with quiet|⟨T,t,all⟩
  · left
    intro a xa
    obtain ⟨E,f,i,EE,Ee,fi,off⟩ := bare_cover bare ee
    have live := (test E e EE (.inl Ee)).resolve_left (fun no => no e Ee ee)
    obtain ⟨U,u,each⟩ := live
    obtain ⟨b,_,eb,hit⟩ := each Q (views_self Q)
    obtain ⟨_,_,p,move⟩ := overlap_move (bare_symmetric bare) Ee u ⟨b,eb,hit⟩
    have Ex := local_incidence ((p.1.2.2 move x).mpr (local_incidence ex))
    exact bare_active bare EE fi off (k:=e) (fun h => h e Ee ee) Ex xa quiet
  refine .inr ⟨T,t,?_⟩
  intro S s
  obtain ⟨a,_,xa,hit⟩ := all S s
  exact ⟨a,xa,hit⟩


/-- Agreement everywhere follows from one shared contact for each
    test on the direction or between units. No selected graph is used. -/
theorem overlap_expand (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (test : ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :
    ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a) :=
  overlap_read bare (overlap_axis_test bare test) (overlap_unit_test test)


theorem overlap_restrict (sym : ∀ x y, Q x y → Q y x)
    (read : ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :
    ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro e x ee _
  obtain ⟨T,t|zero,all⟩ := read e x ee
  · refine .inr ⟨T,t,?_⟩
    intro S s
    obtain ⟨a,ea,hit⟩ := overlap_hit sym ee (views_product sym t (views_product sym s t))
    exact ⟨a,ea,(all S s a ea).mpr hit,hit⟩
  left
  intro a ea xa
  obtain ⟨_,_,j,_,ja⟩ := (all Q (views_self Q) a ea).mp xa
  exact zero j a ja


theorem overlap_forward (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :=
  ⟨given.1,given.2.1,overlap_expand given.2.1 given.2.2⟩


theorem overlap_reverse (prior : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :=
  ⟨prior.1,prior.2.1,overlap_restrict (bare_symmetric prior.2.1) prior.2.2⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHOverlapPolar
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare axis

/-- Two rows on a unit's direction can be compared constructively.
    A live row there lies in the paired orbit of the unit. -/
theorem overlap_axis_compare (ee : Q e e) (ex : Contact.A Q e x) (ey : Contact.A Q e y) :
    Contact.Row Q x y ∨ ¬ Contact.Row Q x y := by
  rcases overlap_axis_decide axis ee ex with z|⟨t,xt⟩
  · rcases overlap_axis_decide axis ee ey with o|⟨u,yu⟩
    · exact .inl (fun a => ⟨fun xa => (z a xa).elim,fun ya => (o a ya).elim⟩)
    exact .inr (fun h => z u ((h u).mpr yu))
  obtain ⟨_,_,p,m⟩ := overlap_reach (overlap_populated axis) (bare_symmetric bare) ee ex xt
  have xy := (p.1.2.2 m y).mp (local_incidence ey)
  rcases xy with row|apart
  · exact .inl row
  exact .inr (fun h => apart ⟨t,(h t).mp xt,xt⟩)


/-- Reaching a common reference by simultaneous projection transports
    the decision on the diagonal. One live endpoint suffices. -/
theorem overlap_compare (yt : Q y t) (x : X) :
    Contact.Row Q x y ∨ ¬ Contact.Row Q x y := by
  obtain ⟨o,d,_,zero,link,_⟩ := (bare x y t).mp yt
  let B := fun a b => Origin Q b ∨ Contact.Row Q a b ∨ ¬ Contact.Row Q a b
  have r : B x y ↔ B d o := by
    apply link
    intro e ee f i fi off k u v a b active uv ea eb ua vb
    have possible := overlap_axis_compare bare axis ee ea eb
    have edge : ActiveLink Q u v a b :=
      fun _ good => good e ee f i fi off k u v a b active uv ea eb ua vb
    have same := projection_diagonal bare edge
    exact ⟨fun _ => .inr possible,fun _ => .inr
      (possible.imp same.mpr (fun no yes => no (same.mp yes)))⟩
  exact (r.mpr (.inl zero)).resolve_left (fun z => z t yt)


omit axis in
/-- Every self-contacting reference has a perpendicular unit. -/
theorem overlap_perpendicular (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) (ee : Q e e) :
    ∃ f, Q f f ∧ (∀ a, Contact.A Q e a → ¬ Q f a) ∧
      (∀ a, Contact.A Q f a → ¬ Q e a) := by
  obtain ⟨E,F,i,EE,Ee,Fi,off⟩ := bare_cover bare ee
  obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) EE Ee ee
  obtain ⟨f,ff,_,left,right⟩ := bare_polar bare EE Fi off
  refine ⟨f,ff,fun a ea => left a
    (local_incidence ((p.1.2.2 m a).mpr (local_incidence ea))),?_⟩
  intro a fa ea
  obtain ⟨b,ba⟩ := p.2.1.2.1 a
  exact right b ((p.2.1.2.2 ba f).mpr fa) ((p.2.2 m ba).mpr ea)


omit axis in
/-- Without a decision about a blank row we can still characterize
    silence by the implication from a shared contact to equality. -/
theorem overlap_silence (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (ff : Q f f) (off : ∀ a, Contact.A Q e a → ¬ Q f a) (x : X) :
    (∀ t, Q f t → Q x t → Contact.Row Q x f) ↔ (∀ a, Contact.A Q e a → ¬ Q x a) := by
  constructor
  · intro same a ea xa
    have fx : Contact.A Q f x := .inr (fun ⟨t,ft,xt⟩ => off a ea ((same t ft xt a).mp xa))
    obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) ff fx xa
    obtain ⟨b,ba⟩ := p.2.1.2.1 a
    exact off b ((p.2.1.2.2 ba e).mpr ea) ((p.2.2 m ba).mpr xa)
  exact fun quiet _ ft xt => bare_silent_meet bare ee quiet off xt ft


/-- The perpendicular unit describes exactly the silent rows,
    including blanks. Thus its direction is independent of its name. -/
theorem overlap_polar (ee : Q e e) (ff : Q f f)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a) (x : X) :
    Contact.A Q f x ↔ (∀ a, Contact.A Q e a → ¬ Q x a) := by
  constructor
  · intro fx
    exact (overlap_silence bare (overlap_populated axis) ee ff off x).mp
      (fun _ ft xt => am_rev (ge_touch (frame_direction.mp fx) ft xt))
  intro quiet
  rcases overlap_compare bare axis ff x with row|ne
  · exact .inl row
  exact .inr (fun ⟨_,ft,xt⟩ => ne (bare_silent_meet bare ee quiet off xt ft))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHOverlapDecision
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- At a given point the old single-table witness exists exactly
    when the presence of a directional contact can be resolved. -/
theorem overlap_decision (ee : Q e e) (x : X) :
    (∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) ↔
    (∃ a, Contact.A Q e a ∧ Q x a) ∨ ¬ ∃ a, Contact.A Q e a ∧ Q x a := by
  have sym := bare_symmetric bare
  constructor
  · rintro ⟨T,t|empty,all⟩
    · obtain ⟨a,ea,answer⟩ := overlap_hit sym ee (views_product sym t (views_product sym (views_self Q) t))
      exact .inl ⟨a,ea,(all Q (views_self Q) a ea).mpr answer⟩
    refine .inr ?_
    rintro ⟨a,ea,xa⟩
    obtain ⟨_,_,i,_,ia⟩ := (all Q (views_self Q) a ea).mp xa
    exact empty i a ia
  rintro (⟨a,ea,xa⟩|silent)
  · obtain ⟨T,b,t,eb,xb,hit,_⟩ := (overlap_propagate bare ret ee (views_self Q) ea).mp xa
    have live := overlap_uniform_of_entry sym ret
    exact ⟨T,.inl t,fun _ s _ ed => overlap_seed bare live ee t xb hit s (.inr ⟨eb,ed⟩)⟩
  refine ⟨fun _ _ => False,.inr (fun _ _ h => h),?_⟩
  intro S s b eb
  have q := views_paired sym s
  obtain ⟨j,jb⟩ := q.2.1.2.1 b
  exact ⟨fun xb => (silent ⟨j,(q.2.1.2.2 jb e).mpr eb,(jb x).mpr xb⟩).elim,
    fun ⟨_,_,_,_,bad⟩ => bad.elim⟩


/-- The exact remaining informational requirement only concerns
    comparisons on an axis and comparisons between units. -/
theorem overlap_upgrade (resolve : ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∃ a, Contact.A Q e a ∧ Q x a) ∨ ¬ ∃ a, Contact.A Q e a ∧ Q x a) :
    ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  have sym := bare_symmetric bare
  intro e x ee eligible
  obtain ⟨T,t|zero,all⟩ := (overlap_decision bare ret ee x).mpr (resolve e x ee eligible)
  · refine .inr ⟨T,t,?_⟩
    intro S s
    obtain ⟨a,ea,answer⟩ := overlap_hit sym ee (views_product sym t (views_product sym s t))
    exact ⟨a,ea,(all S s a ea).mpr answer,answer⟩
  left
  intro a ea xa
  obtain ⟨_,_,j,_,ja⟩ := (all Q (views_self Q) a ea).mp xa
  exact zero j a ja


omit ret in
/-- No selection or solution is used on either side. -/
theorem overlap_boundary :
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) ↔
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∃ a, Contact.A Q e a ∧ Q x a) ∨ ¬ ∃ a, Contact.A Q e a ∧ Q x a) := by
  constructor
  · intro read
    have point := overlap_entry bare (overlap_populated (overlap_back bare read))
    exact ⟨point,fun e x ee _ => (overlap_decision bare point ee x).mp (read e x ee)⟩
  rintro ⟨h,d⟩
  exact overlap_expand bare (overlap_upgrade bare h d)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHOverlapSelection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable {K L : X → X → X → Prop}

theorem overlap_recover (s : rax_solution Q e K L) (ee : Q e e) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :=
  overlap_reverse (directional_recover s ee)


/-- One equation gives both graphs. The last conjunct records the
    same starting statement, including the rule for recording it. -/
theorem overlap_select (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, value x y z ∧ S z e a
    let B (x y b : X) := ∃ z t o, value x y z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    ((∀ x y z, hs_dual C x y z ↔ B x y z) ∧ (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨mark,all⟩ := directional_select (overlap_forward given)
  refine ⟨mark,?_⟩
  intro e ee add mul value S C B
  obtain ⟨sol,unique,obs,dual,back,powers,_⟩ := all e ee
  exact ⟨sol,unique,obs,dual,back,powers,
    (hs_member_rule sol _).mp ⟨overlap_recover sol ee,hs_member_rule sol⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPencilCommon
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- The unit covering a row with a contact has exactly its direction. -/
theorem pencil_cover (xt : Q x t) :
    ∃ g, Q g g ∧ ∀ a, Contact.A Q g a ↔ Contact.A Q x a := by
  obtain ⟨g,_,_,gg,gx,_⟩ := bare_cover bare xt
  obtain ⟨_,_,m,step⟩ := overlap_reach live (bare_symmetric bare) gg gx xt
  exact ⟨g,gg,fun a => ⟨fun ga => local_incidence ((m.1.2.2 step a).mp
    (local_incidence ga)),fun xa => local_incidence ((m.1.2.2 step a).mpr
    (local_incidence xa))⟩⟩


/-- Points on the target axis are silent in the transverse direction. -/
theorem pencil_quiet (ee : Q e e) (back : ∀ a, Contact.A Q f a → ¬ Q e a)
    (ex : Contact.A Q e x) : ∀ a, Contact.A Q f a → ¬ Q x a := by
  intro a fa xa
  obtain ⟨_,_,m,step⟩ := overlap_reach live (bare_symmetric bare) ee ex xa
  obtain ⟨b,ba⟩ := m.2.1.2.1 a
  exact back b ((m.2.1.2.2 ba f).mpr fa) ((m.2.2 step ba).mpr xa)


/-- A direction of agreement exists when one point has a contact. -/
theorem pencil_common (x y t : X) (yt : Q y t) :
    ∃ k, Q k k ∧ Contact.Agree Q k x y := by
  obtain ⟨o,d,_,zero,link,_⟩ := (bare x y t).mp yt
  let B := fun r s => Origin Q s ∨ ∃ k, Q k k ∧ Contact.Agree Q k r s
  have eq : B x y ↔ B d o := by
    apply link
    intro g gg f i fi _ _ r s a b _ rs ga gb _ _
    constructor
    · intro _
      obtain ⟨v,vv,_,back⟩ := overlap_perpendicular bare live gg
      exact .inr ⟨v,vv,fun c vc =>
        ⟨fun ac => (pencil_quiet bare live gg back ga c vc ac).elim,
         fun bc => (pencil_quiet bare live gg back gb c vc bc).elim⟩⟩
    intro _
    obtain ⟨j,jj,dir⟩ := pencil_cover bare live fi
    exact .inr ⟨j,jj,fun c jc => rs c ((dir c).mp jc)⟩
  exact (eq.mpr (.inl zero)).resolve_left (fun z => z t yt)


/-- Silence in any direction missed by a given unit has the same
    meaning. The shared-contact implication is independent of the axis. -/
theorem pencil_transfer (ee : Q e e) (ff : Q f f) (kk : Q k k)
    (ef : ∀ a, Contact.A Q f a → ¬ Q e a)
    (ek : ∀ a, Contact.A Q k a → ¬ Q e a)
    (xk : ∀ a, Contact.A Q k a → ¬ Q x a) :
    ∀ a, Contact.A Q f a → ¬ Q x a :=
  (overlap_silence bare live ff ee ef x).mp ((overlap_silence bare live kk ee ek x).mpr xk)


/-- Check just one row e at the direction of agreement of x and e.
    Either this gives a contact of x, or x misses the polar of e. -/
theorem pencil_detect (ee : Q e e) (ff : Q f f)
    (back : ∀ a, Contact.A Q f a → ¬ Q e a) (test : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a)
    (x : X) : (∀ a, Contact.A Q f a → ¬ Q x a) ∨ ∃ t, Q x t := by
  obtain ⟨k,kk,agree⟩ := pencil_common bare live x e e ee
  rcases test k kk with silent|⟨a,ka,ea⟩
  · exact .inl (pencil_transfer bare live ee ff kk back silent
      (fun a ka xa => silent a ka ((agree a ka).mp xa)))
  exact .inr ⟨a,(agree a ka).mpr ea⟩


/-- Two perpendicular reference rows detect every nonempty row. -/
theorem pencil_support (ee : Q e e) (ff : Q f f)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a)
    (back : ∀ a, Contact.A Q f a → ¬ Q e a)
    (left : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a)
    (right : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q f a) ∨ ∃ a, Contact.A Q k a ∧ Q f a)
    (x : X) : Origin Q x ∨ ∃ t, Q x t := by
  rcases pencil_detect bare live ee ff back left x with xf|hit
  · rcases pencil_detect bare live ff ee off right x with xe|hit
    · exact .inl (bare_transverse_blank bare ee ff off xe xf)
    exact .inr hit
  exact .inr hit

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPencilInterpolate
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
variable (common : ∀ x y t, Q y t → ∃ k, Q k k ∧ Contact.Agree Q k x y)
variable (carry : ∀ k x y u v, Q k k → ActiveLink Q x y u v →
      Contact.Agree Q k x y → ¬ ¬ Contact.Agree Q k u v)
include bare live

/-- A populated row on the reference direction sees exactly the
    directions seen by the reference. -/
theorem pencil_move_hit (ee : Q e e) (ex : Contact.A Q e x) (xt : Q x t)
    (ka : Contact.A Q k a) (ea : Q e a) :
    ∃ b, Contact.A Q k b ∧ Q x b := by
  obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) ee ex xt
  obtain ⟨b,ab⟩ := p.2.1.1 a
  exact ⟨b,(p.2.1.2.2 ab k).mp ka,(p.2.2 m ab).mp ea⟩


/-- Interchange the two directions of a positive comparison. -/
theorem pencil_reciprocal (kk : Q k k) (ka : Contact.A Q k a) (ea : Q e a) :
    ∃ b, Contact.A Q e b ∧ Q k b := by
  have sym := bare_symmetric bare
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym kk ka (sym e a ea)
  obtain ⟨b,be⟩ := p.2.1.2.1 e
  exact ⟨b,(p.2.1.2.2 be e).mpr (.inl am_refl),(p.2.2 m be).mpr (sym e a ea)⟩


/-- A positive entry at a column on the direction fixes the entire
    reading on that direction. -/
theorem pencil_agree_hit (kk : Q k k) (ka : Contact.A Q k a) (xa : Q x a)
    (ya : Q y a) : Contact.Agree Q k x y := by
  have sym := bare_symmetric bare
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym kk ka (sym x a xa)
  exact fun b kb => bare_meeting_reading bare xa ya b
    (local_incidence ((p.1.2.2 m b).mp (local_incidence kb)))


include common in
/-- Interpolate two prescribed columns. One is live on the fixed
    axis and the other has a contact on its perpendicular. -/
theorem pencil_common_contact (ee : Q e e) (ff : Q f f)
    (back : ∀ a, Contact.A Q f a → ¬ Q e a)
    (test : ∀ k, Q k k → (∀ a, Contact.A Q k a → ¬ Q e a) ∨
      ∃ a, Contact.A Q k a ∧ Q e a)
    (ey : Contact.A Q e y) (yu : Q y u) (ft : Contact.A Q f t) (zt : Q z t) :
    ∃ a, Q y a ∧ Q z a := by
  obtain ⟨g,gg,agree⟩ := common z y u yu
  rcases test g gg with quiet|⟨a,ga,ea⟩
  · have silent : ∀ b, Contact.A Q g b → ¬ Q z b := by
      intro b gb zb
      obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) ee ey yu
      obtain ⟨c,cb⟩ := p.2.1.2.1 b
      exact quiet c ((p.2.1.2.2 cb g).mpr gb)
        ((p.2.2 m cb).mpr ((agree b gb).mp zb))
    have along := (overlap_silence bare live gg ee quiet z).mpr silent
    exact ((overlap_silence bare live ff ee back z).mp along t ft zt).elim
  obtain ⟨b,gb,yb⟩ := pencil_move_hit bare live ee ey yu ga ea
  exact ⟨b,yb,(agree b gb).mpr yb⟩

variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

omit bare in
/-- The classification of a row suffices for the live-axis premise
    in the polarity and coverage arguments. -/
theorem pencil_axis_status (ee : Q e e) (ex : Contact.A Q e x) :
    Origin Q x ∨ ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  rcases total x with blank|⟨t,xt⟩
  · exact .inl blank
  exact .inr (live e x t ee ex xt)


/-- Testing the reference against all units also settles the
    reading of every point against this one reference. -/
theorem pencil_fixed_read (ff : Q f f)
    (test : ∀ k, Q k k → (∀ a, Contact.A Q k a → ¬ Q f a) ∨
      ∃ a, Contact.A Q k a ∧ Q f a)
    (x : X) :
    (∀ a, Contact.A Q f a → ¬ Q x a) ∨ ∃ a, Contact.A Q f a ∧ Q x a := by
  rcases total x with zero|⟨t,xt⟩
  · exact .inl (fun a _ => zero a)
  obtain ⟨k,kk,dir⟩ := overlap_cover bare
    (fun _ _ => pencil_axis_status live total) xt
  rcases test k kk with silent|⟨b,kb,fb⟩
  · left
    intro a fa xa
    obtain ⟨b,xb,fb⟩ := pencil_reciprocal bare live ff fa xa
    exact silent b ((dir b).mpr xb) fb
  obtain ⟨a,fa,ka⟩ := pencil_reciprocal bare live kk kb fb
  exact .inr (pencil_move_hit bare live kk ((dir x).mpr (.inl am_refl)) xt fa ka)


/-- If the first reference sees k, the perpendicular to k sees the
    second reference. Match any prescribed transverse column there. -/
theorem pencil_perpendicular_row (ee : Q e e) (ff : Q f f)
    (back : ∀ a, Contact.A Q f a → ¬ Q e a)
    (test : ∀ k, Q k k → (∀ a, Contact.A Q k a → ¬ Q f a) ∨
      ∃ a, Contact.A Q k a ∧ Q f a)
    (kk : Q k k) (ka : Contact.A Q k a) (ea : Q e a)
    (fv : Contact.A Q f v) (vx : Q v x) :
    ∃ p, Q p v ∧ ∀ t, Contact.A Q k t → ¬ Q p t := by
  have axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a :=
    fun _ _ => pencil_axis_status live total
  obtain ⟨j,jj,away,_⟩ := overlap_perpendicular bare live kk
  rcases test j jj with silent|⟨b,jb,fb⟩
  · have ej : Contact.A Q e j := by
      apply (overlap_polar bare axis ff ee back j).mpr
      intro c fc jc
      obtain ⟨b,jb,fb⟩ := pencil_reciprocal bare live ff fc jc
      exact silent b jb fb
    obtain ⟨b,kb,jb⟩ := pencil_move_hit bare live ee ej jj ka ea
    exact (away b kb jb).elim
  obtain ⟨p,jp,vp⟩ := pencil_move_hit bare live ff fv vx jb fb
  exact ⟨p,bare_symmetric bare v p vp,(overlap_polar bare axis kk jj away p).mp jp⟩

include common carry

/-- Two unit rows suffice. Subtract a perpendicular row having the
    required transverse contact. Interpolate the transverse contact
    and the reading of the difference, then cancel the subtraction. -/
theorem pencil_interpolate (ee : Q e e) (ff : Q f f)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a)
    (back : ∀ a, Contact.A Q f a → ¬ Q e a)
    (left : ∀ k, Q k k → (∀ a, Contact.A Q k a → ¬ Q e a) ∨
      ∃ a, Contact.A Q k a ∧ Q e a)
    (right : ∀ k, Q k k → (∀ a, Contact.A Q k a → ¬ Q f a) ∨
      ∃ a, Contact.A Q k a ∧ Q f a)
    (kk : Q k k) (x : X) :
    (∀ t, Contact.A Q k t → ¬ Q x t) ∨ ∃ t, Contact.A Q k t ∧ Q x t := by
  have sym := bare_symmetric bare
  have axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a :=
    fun _ _ => pencil_axis_status live total
  have side := pencil_fixed_read bare live total ff right x
  rcases left k kk with silent|⟨a,ka,ea⟩
  · have fk : Contact.A Q f k := by
      apply (overlap_polar bare axis ee ff off k).mpr
      intro c ec kc
      obtain ⟨b,kb,eb⟩ := pencil_reciprocal bare live ee ec kc
      exact silent b kb eb
    obtain ⟨_,_,p,m⟩ := overlap_reach live sym ff fk kk
    rcases side with quiet|⟨b,fb,xb⟩
    · exact .inl (fun b kb => quiet b
        (local_incidence ((p.1.2.2 m b).mpr (local_incidence kb))))
    exact .inr ⟨b,local_incidence ((p.1.2.2 m b).mp (local_incidence fb)),xb⟩
  rcases side with quiet|⟨v,fv,xv⟩
  · rcases total x with zero|⟨t,xt⟩
    · exact .inl (fun t _ => zero t)
    have ex := (overlap_polar bare axis ff ee back x).mpr quiet
    exact .inr (pencil_move_hit bare live ee ex xt ka ea)
  obtain ⟨p,pv,quiet⟩ := pencil_perpendicular_row bare live total ee ff back right
    kk ka ea fv (sym x v xv)
  obtain ⟨o,d,_,zero,link,_⟩ := (bare x p v).mp pv
  have same := pencil_agree_hit bare live ff fv xv pv
  have ed : Contact.A Q e d := by
    apply (overlap_polar bare axis ff ee back d).mpr
    intro b fb db
    exact carry f x p d o ff link same (fun h => zero b ((h b fb).mp db))
  rcases total d with blank|⟨t,dt⟩
  · have row := (projection_zero bare zero link).mp blank
    exact .inl (fun b kb xb => quiet b kb ((row b).mp xb))
  obtain ⟨z,kz,dz⟩ := pencil_move_hit bare live ee ed dt ka ea
  obtain ⟨b,eb,kb⟩ := pencil_reciprocal bare live kk ka ea
  obtain ⟨c,ec,zc⟩ := pencil_move_hit bare live kk kz (sym d z dz) eb kb
  obtain ⟨r,vr,zr⟩ := pencil_common_contact bare live common ff ee off right
    fv (sym x v xv) ec zc
  have other : ActiveLink Q r p d o := by
    intro B good
    exact good e ee f f ff off k r p d o (fun silent => silent b eb kb)
      (pencil_agree_hit bare live ff fv (sym v r vr) pv) ed
      (.inr (fun ⟨b,_,ob⟩ => zero b ob))
      (pencil_agree_hit bare live kk kz (sym z r zr) dz)
      (fun b kb => ⟨fun pb => (quiet b kb pb).elim,fun ob => (zero b ob).elim⟩)
  have row := projection_unique bare (active_rev link) (active_rev other)
  exact .inr ⟨z,kz,(row z).mpr (sym z r zr)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPencilAgreement
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- Two points agreeing in a direction silent on the projecting axis
    and in a unit direction active there cannot have distinct rows.
    Only positive entry return is used. -/
theorem pencil_not_distinct (ee : Q e e) (fi : Q f i)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a) (jj : Q j j)
    (active : ¬ (∀ a, Contact.A Q e a → ¬ Q j a))
    (fr : Contact.Agree Q f r s) (jr : Contact.Agree Q j r s) :
    ¬ ¬ Contact.Row Q r s := by
  intro distinct
  have impossible {w : X} (ew : Contact.A Q e w) (rw : Contact.Agree Q j r w) : False := by
    have edge : ActiveLink Q r s w w :=
      fun _ good => good e ee f i fi off j r s w w active fr ew ew rw
        (fun t jt => (jr t jt).symm.trans (rw t jt))
    exact distinct ((projection_diagonal bare edge).mpr (fun _ => Iff.rfl))
  have detected : ¬ (∀ b, Contact.A Q j b → ¬ Q r b) := by
    intro silent
    obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
    exact impossible (w:=o) (.inr (fun ⟨b,_,ob⟩ => zero b ob))
      (fun b jb => ⟨fun rb => (silent b jb rb).elim,fun ob => (zero b ob).elim⟩)
  have sym := bare_symmetric bare
  apply active
  intro a ea ja
  apply detected
  intro t jt rt
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym jj jt (sym _ _ rt)
  obtain ⟨w,aw⟩ := p.2.1.1 a
  have ew := (p.2.1.2.2 aw e).mp ea
  have wt := sym _ _ ((p.2.2 m aw).mp ja)
  exact impossible ew (fun b jb => bare_meeting_reading bare rt wt b
    (local_incidence ((p.1.2.2 m b).mp (local_incidence jb))))


/-- If a unit does not read the axis, no row on that axis
    can have a contact anywhere in the unit's direction. -/
theorem pencil_miss (ff : Q f f) (silent : ∀ c, Contact.A Q e c → ¬ Q f c)
    (ea : Contact.A Q e a) (ft : Contact.A Q f t) : ¬ Q a t := by
  intro hit
  have sym := bare_symmetric bare
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym ff ft (sym _ _ hit)
  obtain ⟨b,ba⟩ := p.2.1.2.1 a
  exact silent b ((p.2.1.2.2 ba e).mpr ea) ((p.2.2 m ba).mpr (sym _ _ hit))


/-- Every link preserves the double negation of directional agreement.
    The projection argument needs no classification of any row. -/
theorem pencil_weak (ff : Q f f) (link : ActiveLink Q x y u v) :
    Contact.Agree Q f x y → ¬ ¬ Contact.Agree Q f u v := by
  have same : (¬ ¬ Contact.Agree Q f x y) ↔ (¬ ¬ Contact.Agree Q f u v) := by
    apply link (fun r s => ¬ ¬ Contact.Agree Q f r s)
    intro e ee j i ji off k r s a b active jr ea eb ra sb
    have edge : ActiveLink Q r s a b :=
      fun _ good => good e ee j i ji off k r s a b active jr ea eb ra sb
    have eq := projection_diagonal bare edge
    constructor
    · intro nn no
      apply nn
      intro fr
      have rs : ¬ Contact.Row Q r s := fun row => no (fun t _ => eq.mp row t)
      have silent : ∀ c, Contact.A Q e c → ¬ Q f c :=
        fun c ec fc => pencil_not_distinct bare live ee ji off ff
          (fun h => h c ec fc) jr fr rs
      exact no (fun t ft =>
        ⟨fun ha => (pencil_miss bare live ff silent ea ft ha).elim,
         fun hb => (pencil_miss bare live ff silent eb ft hb).elim⟩)
    intro nn no
    apply nn
    intro ab
    have ne : ¬ Contact.Row Q a b := fun row => no (fun t _ => eq.mpr row t)
    have silent : ∀ c, Contact.A Q e c → ¬ Q f c :=
      fun c ec fc => ne (bare_separate bare ee ji off (k:=f) (fun h => h c ec fc) ea eb ab)
    have align : ¬ Contact.A Q f j := by
      intro fj
      obtain ⟨_,_,p,h⟩ := overlap_reach live (bare_symmetric bare) ff fj ji
      exact no (fun t ft => jr t (local_incidence ((p.1.2.2 h t).mp (local_incidence ft))))
    exact align (.inr (fun ⟨_,ft,jt⟩ =>
      align (.inl (bare_silent_meet bare ee off silent jt ft))))
  exact fun h => same.mp (fun no => no h)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPencilOne
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live
variable (ee : Q e e) (ff : Q f f)
variable (off : ∀ a, Contact.A Q e a → ¬ Q f a)
variable (back : ∀ a, Contact.A Q f a → ¬ Q e a)
variable (test : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a)
include ee ff off back test

/-- On the silent side of the observed direction we can already
    classify rows. The polar itself has no test supplied. -/
theorem pencil_side (quiet : ∀ a, Contact.A Q e a → ¬ Q x a) :
    Origin Q x ∨ ∃ t, Q x t := by
  rcases pencil_detect bare live ee ff back test x with left|hit
  · exact .inl (bare_transverse_blank bare ee ff off quiet left)
  exact .inr hit


/-- A difference of rows agreeing along e is silent there.
    Transport only under double negation suffices against a contact. -/
theorem pencil_difference (zero : Origin Q o)
    (link : ActiveLink Q x y d o) (agree : Contact.Agree Q e x y) :
    Origin Q d ∨ ∃ t, Q d t := by
  apply pencil_side bare live ee ff off back test
  intro t et dt
  exact pencil_weak bare live ee link agree (fun h => zero t ((h t et).mp dt))


/-- To recognize the polar direction, subtract the polar itself.
    A nonzero difference rules out a common contact by cancellation. -/
theorem pencil_polar_axis (quiet : ∀ a, Contact.A Q e a → ¬ Q x a) :
    Contact.A Q f x := by
  obtain ⟨o,d,_,zero,link,_⟩ := (bare x f f).mp ff
  have same : Contact.Agree Q e x f := fun a ea =>
    ⟨fun xa => (quiet a ea xa).elim,fun fa => (off a ea fa).elim⟩
  rcases pencil_difference bare live ee ff off back test zero link same with blank|⟨t,dt⟩
  · exact .inl ((projection_zero bare zero link).mp blank)
  exact .inr (fun ⟨_,fa,xa⟩ => (projection_zero bare zero link).mpr
    (bare_silent_meet bare ee quiet off xa fa) t dt)


/-- On a column z where e has a contact, z minus e is perpendicular
    to e. If it is live we reconstruct z from its two readings, using
    an intersection with the original column e. -/
theorem pencil_cross (ez : Q e z) (ne : ¬ Contact.Row Q z e) :
    ∃ v, Contact.A Q f v ∧ Q z v := by
  have sym := bare_symmetric bare
  obtain ⟨o,d,_,zero,link,_⟩ := (bare z e e).mp ee
  have same := bare_meeting_reading bare (sym _ _ ez) ee
  have quiet : ∀ a, Contact.A Q e a → ¬ Q d a :=
    fun a ea da => pencil_weak bare live ee link same (fun h => zero a ((h a ea).mp da))
  have fd := pencil_polar_axis bare live ee ff off back test quiet
  obtain ⟨t,dt⟩ := (pencil_side bare live ee ff off back test quiet).resolve_left
    (fun zd => ne ((projection_zero bare zero link).mp zd))
  obtain ⟨v,fv,dv⟩ := pencil_move_hit bare live ff fd dt (.inl am_refl) ff
  obtain ⟨w,ew,vw⟩ := pencil_common_contact bare live (pencil_common bare live)
    ee ff back test (.inl am_refl) ee fd (sym _ _ dv)
  have other : ActiveLink Q w e d o := fun _ good =>
    good f ff e e ee back f w e d o (fun no => no f (.inl am_refl) ff)
      (bare_meeting_reading bare (sym _ _ ew) ee) fd
      (.inr (fun ⟨a,_,oa⟩ => zero a oa))
      (pencil_agree_hit bare live ff fv (sym _ _ vw) dv)
      (fun a fa => ⟨fun ea => (back a fa ea).elim,fun oa => (zero a oa).elim⟩)
  have row := projection_unique bare (active_rev link) (active_rev other)
  exact ⟨v,fv,(row v).mpr (sym _ _ vw)⟩


/-- The polar row has a decision at every unit without being tested.
    When e sees k, compare the witnessing column to e by subtraction. -/
theorem pencil_second : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q f a) ∨ ∃ a, Contact.A Q k a ∧ Q f a := by
  have sym := bare_symmetric bare
  intro k kk
  rcases test k kk with silent|⟨z,kz,ez⟩
  · have fk := pencil_polar_axis bare live ee ff off back test (x:=k)
      (fun a ea ka => by
        obtain ⟨b,kb,eb⟩ := pencil_reciprocal bare live ee ea ka
        exact silent b kb eb)
    exact .inr ⟨f,local_incidence fk,ff⟩
  obtain ⟨o,d,_,zero,link,_⟩ := (bare z e e).mp ee
  rcases pencil_difference bare live ee ff off back test zero link
    (bare_meeting_reading bare (sym _ _ ez) ee) with blank|⟨t,dt⟩
  · have ke := views_replace kz ((projection_zero bare zero link).mp blank)
    obtain ⟨_,_,p,m⟩ := overlap_reach live sym kk ke ee
    exact .inl (fun a ka => off a (local_incidence ((p.1.2.2 m a).mp (local_incidence ka))))
  obtain ⟨v,fv,zv⟩ := pencil_cross bare live ee ff off back test ez
    (fun r => (projection_zero bare zero link).mpr r t dt)
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym ff fv (sym _ _ zv)
  obtain ⟨a,az⟩ := p.2.1.2.1 z
  exact .inr ⟨a,(p.2.1.2.2 az k).mpr kz,(p.2.2 m az).mpr (sym _ _ zv)⟩


omit ff off back in
/-- From one fixed row tested against units to every row tested
    against every unit. The second reference is obtained internally. -/
theorem pencil_all (kk : Q k k) (x : X) :
    (∀ t, Contact.A Q k t → ¬ Q x t) ∨ ∃ t, Contact.A Q k t ∧ Q x t := by
  obtain ⟨f,ff,off,back⟩ := overlap_perpendicular bare live ee
  have second := pencil_second bare live ee ff off back test
  have total := pencil_support bare live ee ff off back test second
  exact pencil_interpolate bare live (pencil_common bare live)
    (fun _ _ _ _ _ h => pencil_weak bare live h) total ee ff off back test second kk x

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPencilSeparate
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live
variable (dec : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨ ∃ t, Q x t)
include dec

omit bare in
theorem pencil_axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro e x ee ex
  rcases dec e x ee ex with blank|⟨t,xt⟩
  · exact .inl blank
  exact .inr (live e x t ee ex xt)


/-- At unit directions every simultaneous projection preserves and
    reflects agreement. Only rows on the axis need classification. -/
theorem pencil_agreement (ff : Q f f) (link : ActiveLink Q x y u v) :
    Contact.Agree Q f x y ↔ Contact.Agree Q f u v := by
  have axis := pencil_axis live dec
  apply link (Contact.Agree Q f)
  intro e ee j i ji off k r s a b active jr ea eb ra sb
  have edge : ActiveLink Q r s a b :=
    fun _ good => good e ee j i ji off k r s a b active jr ea eb ra sb
  have same := projection_diagonal bare edge
  rcases overlap_axis_compare bare axis ee ea eb with ab|ne
  · exact ⟨fun _ t _ => ab t,fun _ t _ => same.mpr ab t⟩
  have rs : ¬ Contact.Row Q r s := fun h => ne (same.mp h)
  constructor
  · intro fr t ft
    have silent : ∀ c, Contact.A Q e c → ¬ Q f c :=
      fun c ec fc => pencil_not_distinct bare live ee ji off ff
        (fun h => h c ec fc) jr fr rs
    exact ⟨fun ha => (pencil_miss bare live ff silent ea ft ha).elim,
           fun hb => (pencil_miss bare live ff silent eb ft hb).elim⟩
  intro ab
  have silent : ∀ c, Contact.A Q e c → ¬ Q f c :=
    fun c ec fc => ne (bare_separate bare ee ji off (k:=f) (fun h => h c ec fc) ea eb ab)
  have fj := (overlap_polar bare axis ee ff silent j).mpr off
  obtain ⟨_,_,p,h⟩ := overlap_reach live (bare_symmetric bare) ff fj ji
  exact fun t ft => jr t (local_incidence ((p.1.2.2 h t).mp (local_incidence ft)))


theorem pencil_agreement_live (fi : Q f i) (link : ActiveLink Q x y u v) :
    Contact.Agree Q f x y ↔ Contact.Agree Q f u v := by
  obtain ⟨e,ee,dir⟩ := overlap_cover bare (pencil_axis live dec) fi
  have transfer {r s : X} : Contact.Agree Q f r s ↔ Contact.Agree Q e r s :=
    ⟨fun h t et => h t ((dir t).mp et),fun h t ft => h t ((dir t).mpr ft)⟩
  exact transfer.trans ((pencil_agreement bare live dec ee link).trans transfer.symm)


/-- At any positive column of a proposed comparison, the testing
    direction lies on the column's axis and can therefore be classified.
    This extends the equality even to directions of unknown status. -/
theorem pencil_agreement_all (k : X) (link : ActiveLink Q x y u v) :
    Contact.Agree Q k x y ↔ Contact.Agree Q k u v := by
  have atColumn {b t : X} (kt : Contact.A Q k t) (bt : Q b t) :
      Contact.Agree Q k x y ↔ Contact.Agree Q k u v := by
    obtain ⟨e,ee,dir⟩ := overlap_cover bare (pencil_axis live dec) (bare_symmetric bare _ _ bt)
    rcases dec e k ee ((dir k).mpr (local_incidence kt)) with zero|⟨i,ki⟩
    · have all (c : X) : Contact.A Q k c := .inr (fun ⟨a,ka,_⟩ => zero a ka)
      have row {r s : X} : Contact.Agree Q k r s ↔ Contact.Row Q r s :=
        ⟨fun h a => h a (all a),fun h a _ => h a⟩
      exact row.trans ((projection_diagonal bare link).trans row.symm)
    exact pencil_agreement_live bare live dec ki link
  exact ⟨fun h t kt =>
      ⟨fun ut => ((atColumn kt ut).mp h t kt).mp ut,fun vt => ((atColumn kt vt).mp h t kt).mpr vt⟩,
    fun h t kt =>
      ⟨fun xt => ((atColumn kt xt).mpr h t kt).mp xt,fun yt => ((atColumn kt yt).mpr h t kt).mpr yt⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPencilPin
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S H G A B : X → X → Prop}
variable {e x y i j u v t : X}

/-- A shared column carries agreement of the two images from one
    endpoint to the other by comparing the two images of the column. -/
theorem pencil_bridge (sym : ∀ x y, Q x y → Q y x)
    (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (ei : H e i) (ej : A e j) (ij : Contact.Row Q i j)
    (xu : H x u) (xv : A x v) (et : Q e t) (xt : Q x t) :
    Contact.Row Q u v := by
  obtain ⟨a,ta⟩ := p.2.1.1 t
  obtain ⟨b,tb⟩ := q.2.1.1 t
  have ab := (q.2.1.2.2 tb a).mp
    (local_incidence ((p.2.1.2.2 ta t).mp (.inl am_refl)))
  have same := ge_touch (frame_direction.mp ab) (sym _ _ ((p.2.2 ei ta).mp et))
    (sym _ _ ((ij b).mpr ((q.2.2 ej tb).mp et)))
  have uv := (q.1.2.2 xv u).mp (local_incidence ((p.1.2.2 xu x).mp (.inl am_refl)))
  exact ge_touch (frame_direction.mp uv) ((p.2.2 xu ta).mp xt)
    (sym _ _ ((same v).mpr (sym _ _ ((q.2.2 xv tb).mp xt))))


/-- Compare outputs in their common direction. If no contact joins
    them, the bridge rules out a contact between the inputs as well.
    The second input then lies on the reference direction. -/
theorem pencil_live (sym : ∀ x y, Q x y → Q y x)
    (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (xt : Q x t)
    (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (ei : H e i) (ej : A e j) (ij : Contact.Row Q i j)
    (xu : H x u) (xv : A x v) : Contact.Row Q u v := by
  have uv := (q.1.2.2 xv u).mp (local_incidence ((p.1.2.2 xu x).mp (.inl am_refl)))
  rcases uv with vu|disjoint
  · exact am_rev vu
  have ex : Contact.A Q e x := by
    right
    rintro ⟨a,ea,xa⟩
    have row := pencil_bridge sym p q ei ej ij xu xv ea xa
    obtain ⟨b,tb⟩ := p.2.1.1 t
    have ub := (p.2.2 xu tb).mp xt
    exact disjoint ⟨b,ub,(row b).mp ub⟩
  obtain ⟨_,_,m,h⟩ := overlap_reach axis sym ee ex xt
  exact overlap_pin axis sym ee m h p q ei ej xu xv ij

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- Agreement at one unit determines every entry. Positive answers
    provide all the information needed about the input row. -/
theorem pencil_pin (ee : Q e e) (r : SameViews Q R) (s : SameViews Q S)
    (agree : ∀ a, R e a ↔ S e a) : ∀ x y, R x y ↔ S x y := by
  have sym := bare_symmetric bare
  have axis := overlap_uniform_of_entry sym ret
  have p := views_paired sym r
  have q := views_paired sym s
  obtain ⟨i,ei⟩ := p.1.1 e
  obtain ⟨j,ej⟩ := q.1.1 e
  have ij : Contact.Row Q i j := fun b => (ei b).symm.trans ((agree b).trans (ej b))
  intro x y
  obtain ⟨u,xu⟩ := p.1.1 x
  obtain ⟨v,xv⟩ := q.1.1 x
  refine (xu y).trans (Iff.trans ?_ (xv y).symm)
  constructor
  · intro uy
    obtain ⟨t,ty⟩ := p.2.1.2.1 y
    have xt := (p.2.2 xu ty).mpr uy
    exact (pencil_live sym axis ee xt p q ei ej ij xu xv y).mp uy
  intro vy
  obtain ⟨t,ty⟩ := q.2.1.2.1 y
  have xt := (q.2.2 xv ty).mpr vy
  exact (pencil_live sym axis ee xt p q ei ej ij xu xv y).mpr vy


/-- A single positive cell determines the entire admissible table.
    Move a unit to its row, apply the preceding result and cancel
    the common change of rows by surjectivity. -/
theorem pencil_cell_unique (r : SameViews Q R) (s : SameViews Q S) (rx : R x y) (sx : S x y) :
    ∀ a b, R a b ↔ S a b := by
  have sym := bare_symmetric bare
  obtain ⟨t,ty⟩ := (views_paired sym r).2.1.2.1 y
  have xt := (ty x).mpr rx
  obtain ⟨e,_,_,ee,ex,_⟩ := bare_cover bare xt
  obtain ⟨_,_,m,h⟩ := overlap_reach (overlap_uniform_of_entry sym ret) sym ee ex xt
  obtain ⟨T,tv,row,_⟩ := views_table sym m
  have same := overlap_equal sym r s (x:=x) (e:=x) (.inl am_refl) rx sx
  have all := pencil_pin bare ret ee (views_product sym tv r) (views_product sym tv s)
    (fun b => (views_through r (row e x h)).trans
      ((same b).trans (views_through s (row e x h)).symm))
  intro a b
  obtain ⟨d,da⟩ := m.1.2.1 a
  exact (views_through r (row d a da)).symm.trans
    ((all d b).trans (views_through s (row d a da)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPencilFamily
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R : X → X → Prop}
variable {e k t x : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- A witness at a single contact reproduces the entire table
    under repeated reading. The two factors coincide. -/
theorem pencil_square (ee : Q e e) (r : SameViews Q R) :
    ∃ T, SameViews Q T ∧ ∀ a b, R a b ↔ ReadThrough Q T T a b := by
  have sym := bare_symmetric bare
  have p := views_paired sym r
  obtain ⟨x,ex⟩ := p.1.1 e
  have along := (p.1.2.2 ex e).mp (.inl am_refl)
  obtain ⟨a,_,hit⟩ := overlap_hit sym ee r
  obtain ⟨T,b,t,xb,sq,_⟩ := (ret e x ee along Q (views_self Q) a).mp ((ex a).mp hit)
  exact ⟨T,t,pencil_cell_unique bare ret r (views_product sym t t) ((ex b).mpr xb) sq⟩


/-- A live reference reaches every live point of its direction.
    The table carrying it there is unique on every cell. -/
theorem pencil_transport (kt : Q k t) (kx : Contact.A Q k x) (live : ∃ b, Q x b) :
    ∃ R, SameViews Q R ∧ (∀ b, R k b ↔ Q x b) ∧
      ∀ S, SameViews Q S → (∀ b, S k b ↔ Q x b) → ∀ a b, R a b ↔ S a b := by
  obtain ⟨b,xb⟩ := live
  have sym := bare_symmetric bare
  have axis := overlap_uniform_of_entry sym ret
  obtain ⟨e,_,_,ee,ek,_⟩ := bare_cover bare kt
  obtain ⟨_,_,p,h⟩ := overlap_reach axis sym ee ek kt
  have ex := local_incidence ((p.1.2.2 h x).mpr (local_incidence kx))
  obtain ⟨_,_,q,v⟩ := overlap_reach axis sym ee ex xb
  have m := repeat_paired.mpr (sc_join (rb_shift_back (repeat_paired.mp p)) (repeat_paired.mp q))
  obtain ⟨R,r,row,_⟩ := views_table sym m
  have name := row k x ⟨e,h,v⟩
  exact ⟨R,r,name,fun _ s other => pencil_cell_unique bare ret r s ((name b).mpr xb) ((other b).mpr xb)⟩


/-- Existence of a reading in the direction of any live point
    is equivalent to the cell occurring in one admissible table. -/
theorem pencil_visible (kt : Q k t) (x : X) :
    (∃ a, Contact.A Q k a ∧ Q x a) ↔ ∃ R, SameViews Q R ∧ R k x := by
  have sym := bare_symmetric bare
  constructor
  · rintro ⟨a,ka,xa⟩
    obtain ⟨R,r,row,_⟩ := pencil_transport bare ret kt ka ⟨x,sym _ _ xa⟩
    exact ⟨R,r,(row x).mpr (sym _ _ xa)⟩
  rintro ⟨R,r,hit⟩
  have p := views_paired sym r
  obtain ⟨a,ka⟩ := p.1.1 k
  exact ⟨a,(p.1.2.2 ka k).mp (.inl am_refl),sym _ _ ((ka x).mp hit)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPencilReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
include bare

/-- Restricted testing is sufficient for the positive return on
    any axis. In particular, silence there would contradict a hit. -/
theorem pencil_positive (read : ∀ k x t, Q k k → (Contact.Row Q x e ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro k x t kk kx xt
  rcases read k x t kk (.inr kx) xt with quiet|⟨T,m,all⟩
  · obtain ⟨g,f,i,gg,gk,fi,off⟩ := bare_cover bare kk
    rcases read g k k gg (.inr gk) kk with no|⟨T,m,all⟩
    · exact (no k gk kk).elim
    obtain ⟨b,_,kb,hit⟩ := all Q (views_self Q)
    obtain ⟨_,_,p,step⟩ := overlap_move (bare_symmetric bare) gk m ⟨b,kb,hit⟩
    have gx := local_incidence ((p.1.2.2 step x).mpr (local_incidence kx))
    exact (bare_active bare gg fi off (k:=k) (fun h => h k gk kk) gx xt quiet).elim
  exact ⟨T,m,fun S h => (all S h).imp (fun _ line => line.2)⟩


omit bare in
theorem pencil_reference (ej : Q e j) (read : ∀ k x t, Q k k → (Contact.Row Q x e ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a := by
  intro k kk
  rcases read k e j kk (.inl am_refl) ej with quiet|⟨_,_,all⟩
  · exact .inl quiet
  exact .inr ((all Q (views_self Q)).imp (fun _ h => ⟨h.1,h.2.1⟩))


/-- A reference row needs only one ordinary contact. The projection
    equation supplies a unit and a paired action carrying it to that row. -/
theorem pencil_from_hit (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) (ij : Q i j)
    (test : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q i a) ∨ ∃ a, Contact.A Q k a ∧ Q i a) (kk : Q k k) (x : X) :
    (∀ a, Contact.A Q k a → ¬ Q x a) ∨ ∃ a, Contact.A Q k a ∧ Q x a := by
  obtain ⟨e,_,_,ee,ei,_⟩ := bare_cover bare ij
  obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) ee ei ij
  refine pencil_all bare live ee ?_ kk x
  intro g gg
  rcases test g gg with no|⟨a,ga,ia⟩
  · left
    intro b gb eb
    obtain ⟨a,ba⟩ := p.2.1.1 b
    exact no a ((p.2.1.2.2 ba g).mp gb) ((p.2.2 m ba).mp eb)
  obtain ⟨b,ba⟩ := p.2.1.2.1 a
  exact .inr ⟨b,(p.2.1.2.2 ba g).mpr ga,(p.2.2 m ba).mpr ia⟩


/-- The support decision restricted to one row is precisely enough.
    The family of tables is already recovered by the entry equations. -/
theorem pencil_boundary (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a) :
    ((∃ x y, Q x y) ∧ (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∃ a, Contact.A Q e a ∧ Q x a) ∨ ¬ ∃ a, Contact.A Q e a ∧ Q x a)) ↔
    ∃ e, Q e e ∧ ∀ k, Q k k →
      (∃ R, SameViews Q R ∧ R k e) ∨ ¬ ∃ R, SameViews Q R ∧ R k e := by
  constructor
  · rintro ⟨hit,dec⟩
    obtain ⟨e,_,ee,_⟩ := bare_unit bare hit
    refine ⟨e,ee,?_⟩
    intro k kk
    have vis := pencil_visible bare ret kk e
    exact (dec k e kk (.inr ee)).imp vis.mp (fun no h => no (vis.mpr h))
  rintro ⟨e,ee,fixed⟩
  have live := overlap_uniform_of_entry (bare_symmetric bare) ret
  have test : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a := by
    intro k kk
    rcases fixed k kk with h|n
    · exact .inr ((pencil_visible bare ret kk e).mpr h)
    exact .inl (fun a ka ea => n ((pencil_visible bare ret kk e).mp ⟨a,ka,ea⟩))
  refine ⟨⟨e,e,ee⟩,fun k x kk _ => ?_⟩
  rcases pencil_all bare live ee test kk x with quiet|hit
  · exact .inr (fun ⟨a,ka,xa⟩ => quiet a ka xa)
  exact .inl hit


omit bare in
/-- Compare the two inputs directly, before either solution graph. -/
theorem pencil_forward (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) := by
  obtain ⟨base,i,j,ij,read⟩ := given
  have live := pencil_positive base read
  have test := pencil_reference ij read
  refine ⟨⟨i,j,ij⟩,base,overlap_upgrade base (overlap_entry base live) ?_⟩
  intro k x kk _
  rcases pencil_from_hit base live ij test kk x with quiet|hit
  · exact .inr (fun ⟨a,ka,xa⟩ => quiet a ka xa)
  exact .inl hit


omit bare in
theorem pencil_reverse (prior : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a := by
  obtain ⟨hit,base,all⟩ := prior
  obtain ⟨e,_,ee,_⟩ := bare_unit base hit
  refine ⟨base,e,e,ee,?_⟩
  intro k x t kk whereAt _
  rcases whereAt with row|kx
  · exact all k x kk (.inr ((row x).mpr (bare_symmetric base x e ((row e).mpr ee))))
  exact all k x kk (.inl kx)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPencilValues
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- A live row on the axis is detected in a view at the reference. -/
theorem pencil_scalar_hit (ee : Q e e) (ez : Contact.A Q e z) (zt : Q z t) :
    ∃ S, SameViews Q S ∧ S e z := by
  have live := overlap_uniform_of_entry (bare_symmetric bare) ret
  exact (pencil_visible bare ret ee z).mp (pencil_move_hit bare live ee ez zt (.inl am_refl) ee)


/-- Scalars with the same readings in all admissible tables have
    the same complete row. A single positive entry supplies a test. -/
theorem pencil_scalar_eq (ee : Q e e) (ez : Contact.A Q e z) (ew : Contact.A Q e w)
    (same : ∀ S, SameViews Q S → (S e z ↔ S e w)) : Contact.Row Q z w := by
  have sym := bare_symmetric bare
  have see {S} (s : SameViews Q S) (sz : S e z) (sw : S e w) : Contact.Row Q z w := by
    obtain ⟨i,ei⟩ := (views_paired sym s).1.1 e
    have zi := sym _ _ ((ei z).mp sz)
    obtain ⟨_,_,p,h⟩ := overlap_reach (overlap_uniform_of_entry sym ret) sym ee ez zi
    exact ge_touch (frame_direction.mp (local_incidence ((p.1.2.2 h w).mp (local_incidence ew))))
      zi (sym _ _ ((ei w).mp sw))
  intro a
  constructor
  · intro za
    obtain ⟨S,s,sz⟩ := pencil_scalar_hit bare ret ee ez za
    exact (see s sz ((same S s).mp sz) a).mp za
  intro wa
  obtain ⟨S,s,sw⟩ := pencil_scalar_hit bare ret ee ew wa
  exact (see s ((same S s).mpr sw) sw a).mpr wa


/-- At any positive cell of any admissible table, the corresponding
    scalar already exists and is unique up to equality of rows. -/
theorem pencil_positive_value (ee : Q e e) (r : SameViews Q R) (yx : R y x) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∃ z, value x y z ∧ R e z ∧ ∀ w, value x y w → Contact.Row Q z w := by
  intro value
  obtain ⟨z,ez,rz⟩ := overlap_hit (bare_symmetric bare) ee r
  have v : value x y z := ⟨ez,fun _ s =>
    ⟨fun sy => (pencil_cell_unique bare ret r s yx sy e z).mp rz,
     fun sz => (pencil_cell_unique bare ret r s rz sz y x).mp yx⟩⟩
  exact ⟨z,v,rz,fun _ w => pencil_scalar_eq bare ret ee ez w.1
    (fun S s => (v.2 S s).symm.trans (w.2 S s))⟩


/-- The original table is recovered exactly as the level one of
    the scalar graph, without a decision on any other cell. -/
theorem pencil_level_one (ee : Q e e) (x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    Q y x ↔ value x y e := by
  intro value
  refine ⟨fun yx => ⟨.inl am_refl,?_⟩,fun h => (h.2 Q (views_self Q)).mpr ee⟩
  intro R r
  exact ⟨fun h => (pencil_cell_unique bare ret (views_self Q) r yx h e e).mp ee,
    fun h => (pencil_cell_unique bare ret (views_self Q) r ee h y x).mp yx⟩


omit bare ret in
/-- The blank reading is characterized by absence from all tables. -/
theorem pencil_level_zero (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (e x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    (¬ ∃ R, SameViews Q R ∧ R y x) ↔ value x y o := by
  intro value
  have no {R} (r : SameViews Q R) : ¬ R e o := by
    obtain ⟨i,ei⟩ := views_row (views_reverse r) e
    exact fun h => zero i (sym _ _ ((ei o).mp h))
  exact ⟨fun h => ⟨.inr (fun ⟨a,_,oa⟩ => zero a oa),
    fun R r => ⟨fun rx => (h ⟨R,r,rx⟩).elim,fun ro => (no r ro).elim⟩⟩,
    fun h ⟨R,r,rx⟩ => no r ((h.2 R r).mp rx)⟩


/-- A value, when represented, has a unique row.
    The case split is needed exactly for representation by either a
    blank or a scalar with a positive row. -/
theorem pencil_value_iff (ee : Q e e) (x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ((∃ R, SameViews Q R ∧ R y x) ∨ ¬ ∃ R, SameViews Q R ∧ R y x) ↔
      ∃ z, value x y z ∧ (Origin Q z ∨ ∃ t, Q z t) := by
  intro value
  have sym := bare_symmetric bare
  constructor
  · rintro (⟨R,r,yx⟩|absent)
    · obtain ⟨z,h,rz,_⟩ := pencil_positive_value bare ret ee r yx
      obtain ⟨i,ei⟩ := views_row (views_reverse r) e
      exact ⟨z,h,.inr ⟨i,sym _ _ ((ei z).mp rz)⟩⟩
    obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
    exact ⟨o,(pencil_level_zero sym zero e x y).mp absent,.inl zero⟩
  rintro ⟨z,v,zero|⟨t,zt⟩⟩
  · exact .inr ((pencil_level_zero sym zero e x y).mpr v)
  obtain ⟨S,s,sz⟩ := pencil_scalar_hit bare ret ee v.1 zt
  exact .inl ⟨S,s,(v.2 S s).mpr sz⟩


theorem pencil_value_unique (ee : Q e e) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∀ x y z w, value x y z → value x y w → Contact.Row Q z w := by
  intro value x y z w v h
  exact pencil_scalar_eq bare ret ee v.1 h.1 (fun R r => (v.2 R r).symm.trans (h.2 R r))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPencilProduct
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- On the unit axis, an admissible table naming the factor acts on
    any point by the very multiplication used in the cubic graphs. -/
theorem pencil_product (ee : Q e e) (r : SameViews Q R)
    (ea : ∀ t, R e t ↔ Q a t) :
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    ∀ x y, mul a x y ↔ ∀ t, R x t ↔ Q y t := by
  intro mul x y
  refine ⟨?_,fun name => .inr ⟨R,r,ea,name⟩⟩
  rintro (⟨zero,_⟩|⟨S,s,h,m⟩)
  · obtain ⟨t,_,rt⟩ := overlap_hit (bare_symmetric bare) ee r
    exact (zero t ((ea t).mp rt)).elim
  exact fun t => (pencil_pin bare ret ee r s (fun b => (ea b).trans (h b).symm) x t).trans (m t)


/-- A factor with one contact has an action on all points. It is
    invertible even on rows whose support has not been decided. -/
theorem pencil_inverse (ee : Q e e) (ea : Contact.A Q e a) (at' : Q a t) :
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    (∀ x, ∃ y, mul a x y ∧ ∀ z, mul a x z → Contact.Row Q y z) ∧
    ∃ b, Contact.A Q e b ∧ (∃ i, Q b i) ∧ mul a b e ∧ mul b a e ∧
      ∀ x y, mul a x y ↔ mul b y x := by
  intro mul
  obtain ⟨R,r,name,_⟩ := pencil_transport bare ret ee ea ⟨t,at'⟩
  have product := pencil_product bare ret ee r name
  constructor
  · intro x
    obtain ⟨y,xy⟩ := views_row (views_reverse r) x
    exact ⟨y,(product x y).mpr xy,fun z xz u => (xy u).symm.trans ((product x z).mp xz u)⟩
  have sym := bare_symmetric bare
  obtain ⟨S,s,rs,sr⟩ := views_inverse sym r
  obtain ⟨b,eb⟩ := views_row (views_reverse s) e
  have inv := pencil_product bare ret ee s eb
  have swap (x y : X) : mul a x y ↔ mul b y x :=
    ⟨fun xy => (inv y x).mpr (fun u =>
      (views_through s ((product x y).mp xy)).symm.trans (rs x u)),
     fun yx => (product x y).mpr (fun u =>
      (views_through r ((inv y x).mp yx)).symm.trans (sr y u))⟩
  obtain ⟨i,_,si⟩ := overlap_hit sym ee s
  exact ⟨b,((views_paired sym s).1.2.2 eb e).mp (.inl am_refl),⟨i,(eb i).mp si⟩,
    (swap b e).mpr ((inv e b).mpr eb),(swap e a).mp ((product e a).mpr name),swap⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPencilSelection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable {K L : X → X → X → Prop}

theorem pencil_recover (s : rax_solution Q e K L) (ee : Q e e) :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a :=
  pencil_reverse (overlap_recover s ee)


/-- One equation gives both graphs. The last conjunct records the
    same starting statement, including the rule for recording it. -/
theorem pencil_select (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, value x y z ∧ S z e a
    let B (x y b : X) := ∃ z t o, value x y z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    ((∀ x y z, hs_dual C x y z ↔ B x y z) ∧ (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨mark,all⟩ := overlap_select (pencil_forward given)
  refine ⟨mark,?_⟩
  intro e ee add mul value S C B
  obtain ⟨sol,unique,obs,dual,back,powers,_⟩ := all e ee
  exact ⟨sol,unique,obs,dual,back,powers,
    (hs_member_rule sol _).mp ⟨pencil_recover sol ee,hs_member_rule sol⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHStableRows
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
include bare

/-- A positive column supplies a difference ending at a blank. The
    difference is blank by double negation, hence the rows coincide. -/
theorem stable_row (h : ¬ ¬ Contact.Row Q x y) : Contact.Row Q x y := by
  have go {a b : X} (nn : ¬ ¬ Contact.Row Q a b) (t : X) (bt : Q b t) : Q a t := by
    obtain ⟨o,d,_,zero,link,_⟩ := (bare a b t).mp bt
    have vanishes := projection_zero bare zero link
    have blank : Origin Q d := fun i di => nn (fun ab => vanishes.mpr ab i di)
    exact (vanishes.mp blank t).mpr bt
  exact fun t => ⟨go (fun no => h (fun xy => no (fun i => (xy i).symm))) t, go h t⟩

variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include live

/-- A transverse pair separates all rows. Even double negations
    of the two readings suffice. -/
theorem stable_separation (ee : Q e e) (fi : Q f i)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a) (jj : Q j j)
    (active : ¬ (∀ a, Contact.A Q e a → ¬ Q j a)) :
    Contact.Row Q x y ↔ (¬ ¬ Contact.Agree Q f x y) ∧ (¬ ¬ Contact.Agree Q j x y) := by
  refine ⟨fun h => ⟨fun no => no (fun t _ => h t),fun no => no (fun t _ => h t)⟩,?_⟩
  rintro ⟨nf,nj⟩
  exact stable_row bare (fun no => nf (fun hf => nj (fun hj =>
    pencil_not_distinct bare live ee fi off jj active hf hj no)))


/-- Testing against a refutation permits any direction, including
    one for which neither a contact nor blankness has been given. -/
theorem stable_transport (k : X) (link : ActiveLink Q x y u v) :
    (¬ ¬ Contact.Agree Q k x y) ↔ (¬ ¬ Contact.Agree Q k u v) := by
  have go {a b c d : X} (edge : ActiveLink Q a b c d)
      (pos : ¬ ¬ Contact.Agree Q k a b) (no : ¬ Contact.Agree Q k c d) : False := by
    apply pos
    intro ab
    have blank : Origin Q k := by
      intro t kt
      obtain ⟨j,jj,dir⟩ := pencil_cover bare live kt
      exact pencil_weak bare live jj edge (fun z jz => ab z ((dir z).mp jz))
        (fun cd => no (fun z kz => cd z ((dir z).mpr kz)))
    have row : Contact.Row Q a b := fun t => ab t (.inr (fun ⟨z,kz,_⟩ => blank z kz))
    exact no (fun t _ => (projection_diagonal bare edge).mp row t)
  exact ⟨go link,go (active_rev link)⟩


/-- A reading of a difference against a blank is entirely negative. -/
theorem stable_difference (k : X) (zero : Origin Q o) (link : ActiveLink Q x y d o) :
    (¬ ¬ Contact.Agree Q k x y) ↔ ∀ t, Contact.A Q k t → ¬ Q d t := by
  apply (stable_transport bare live k link).trans
  exact ⟨fun nn t kt dt => nn (fun h => zero t ((h t kt).mp dt)),
    fun quiet no => no (fun t kt => ⟨fun dt => (quiet t kt dt).elim,fun ot => (zero t ot).elim⟩)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHStableSides
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- For testing a negative conclusion, one may project any given row
    onto an axis in a direction active there. -/
theorem stable_project (kk : Q k k) (zero : Origin Q o)
    (active : ¬ (∀ t, Contact.A Q e t → ¬ Q k t)) (x : X) :
    ¬ ¬ ∃ a, Contact.A Q e a ∧ Contact.Agree Q k x a := by
  intro no
  have sym := bare_symmetric bare
  have quiet : ∀ t, Contact.A Q k t → ¬ Q x t := by
    intro t kt xt
    apply active
    intro b eb kb
    obtain ⟨a,ea,ta⟩ := pencil_move_hit bare live kk kt (sym _ _ xt) eb kb
    exact no ⟨a,ea,pencil_agree_hit bare live kk kt xt (sym _ _ ta)⟩
  exact no ⟨o,.inr (fun ⟨i,_,oi⟩ => zero i oi),fun i ki =>
    ⟨fun xi => (quiet i ki xi).elim,fun oi => (zero i oi).elim⟩⟩


/-- Equal increments have equal transverse readings on opposite
    sides. Project the four corners along k with the same first image.
    Cancellation on the projecting axis identifies the other images. -/
theorem stable_rectangle (ee : Q e e) (ff : Q f f)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a)
    (kk : Q k k) (link : ActiveLink Q x y u v)
    (xy : Contact.Agree Q f x y) (xu : Contact.Agree Q k x u) :
    ¬ ¬ Contact.Agree Q k y v := by
  intro no
  apply pencil_weak bare live ff link xy
  intro uv
  have active : ¬ (∀ t, Contact.A Q e t → ¬ Q k t) := by
    intro silent
    have apart : ¬ Contact.A Q k f := by
      intro kf
      obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) kk kf ff
      apply no
      intro a ka
      have fa := local_incidence ((p.1.2.2 m a).mp (local_incidence ka))
      exact (xy a fa).symm.trans ((xu a ka).trans (uv a fa))
    exact apart (.inr (fun ⟨_,kt,ft⟩ =>
      apart (.inl (bare_silent_meet bare ee off silent ft kt))))
  obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
  have project := stable_project bare live kk zero active
  apply project x
  rintro ⟨a,ea,xa⟩
  apply project y
  rintro ⟨b,eb,yb⟩
  apply project v
  rintro ⟨c,ec,vc⟩
  have left : ActiveLink Q x y a b :=
    fun _ good => good e ee f f ff off k x y a b active xy ea eb xa yb
  have right : ActiveLink Q u v a c :=
    fun _ good => good e ee f f ff off k u v a c active uv ea ec
      (fun t kt => (xu t kt).symm.trans (xa t kt)) vc
  have bc := bare_projection_cancel bare (active_join (active_rev left) (active_join link right))
  exact no (fun t kt => (yb t kt).trans ((bc t).trans (vc t kt).symm))


/-- The direction transverse to the displacement can be recovered
    whichever of its two endpoints has a positive column. -/
theorem stable_unit_side (kk : Q k k) (link : ActiveLink Q x y u v)
    (xu : Contact.Agree Q k x u) : ¬ ¬ Contact.Agree Q k y v := by
  intro no
  have impossible {f : X} (ff : Q f f) (xy : Contact.Agree Q f x y) : False := by
    obtain ⟨_,ee,_,off⟩ := overlap_perpendicular bare live ff
    exact stable_rectangle bare live ee ff off kk link xy xu no
  have blankY : Origin Q y := by
    intro t yt
    obtain ⟨_,ff,xy⟩ := pencil_common bare live x y t yt
    exact impossible ff xy
  have bx : Origin Q x := by
    intro t xt
    obtain ⟨_,ff,yx⟩ := pencil_common bare live y x t xt
    exact impossible ff (fun i fi => (yx i fi).symm)
  exact impossible kk (fun t _ => ⟨fun xt => (bx t xt).elim,fun yt => (blankY t yt).elim⟩)


omit live in
/-- Cancellation permits different names of the common point. -/
theorem stable_cancel (link : ActiveLink Q x y u v) (row : Contact.Row Q x u) :
    Contact.Row Q y v := by
  have go {a b c d : X} (l : ActiveLink Q a b c d) (ac : Contact.Row Q a c)
      (t : X) (bt : Q b t) : Q d t := by
    obtain ⟨_,_,_,zero,left,_⟩ := (bare a b t).mp bt
    have rename := projection_rename left (fun h => zero t ((h t).mp bt)) ac am_refl
    exact (bare_projection_cancel bare (active_join (active_rev rename) l) t).mp bt
  exact fun t => ⟨go link row t,go (active_rev link) (fun i => (row i).symm) t⟩


/-- Along every direction, moving by one common displacement
    preserves and reflects double-negated agreement. -/
theorem stable_sides (k : X) (link : ActiveLink Q x y u v) :
    (¬ ¬ Contact.Agree Q k x u) ↔ (¬ ¬ Contact.Agree Q k y v) := by
  have go {a b c d : X} (l : ActiveLink Q a b c d)
      (h : ¬ ¬ Contact.Agree Q k a c) (no : ¬ Contact.Agree Q k b d) : False := by
    apply h
    intro ac
    have blank : Origin Q k := by
      intro t kt
      obtain ⟨_,jj,dir⟩ := pencil_cover bare live kt
      exact stable_unit_side bare live jj l (fun z jz => ac z ((dir z).mp jz))
        (fun bd => no (fun z kz => bd z ((dir z).mpr kz)))
    have row : Contact.Row Q a c := fun t => ac t (.inr (fun ⟨i,ki,_⟩ => blank i ki))
    exact no (fun t _ => stable_cancel bare l row t)
  exact ⟨go link,go (projection_flip link)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHStableReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

/-- Extract the entry equations and settle the comparison at EVERY
    unit. The decision is a conclusion of the full test. -/
theorem stable_full_read (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    ∀ e, Q e e → ∀ k, Q k k →
      (∃ R, SameViews Q R ∧ R k e) ∨ ¬ ∃ R, SameViews Q R ∧ R k e := by
  obtain ⟨hit,bare,all⟩ := overlap_forward (pencil_forward given)
  obtain ⟨ret,dec⟩ := (overlap_boundary bare).mp all
  refine ⟨⟨hit,bare,ret⟩,?_⟩
  intro e ee k kk
  have same := pencil_visible bare ret kk e
  exact (dec k e kk (.inr ee)).imp same.mp (fun no h => no (same.mpr h))


/-- Precisely what is set aside in the weaker question. Neither
    implication needs the existence of a solution or any motion. -/
theorem stable_full_iff :
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) ↔
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    ∃ e, Q e e ∧ ∀ k, Q k k →
      (∃ R, SameViews Q R ∧ R k e) ∨ ¬ ∃ R, SameViews Q R ∧ R k e := by
  constructor
  · intro h
    obtain ⟨entries,all⟩ := stable_full_read h
    obtain ⟨e,_,ee,_⟩ := bare_unit entries.2.1 entries.1
    exact ⟨entries,e,ee,all e ee⟩
  rintro ⟨⟨hit,bare,ret⟩,test⟩
  have dec := ((pencil_boundary bare ret).mpr test).2
  exact pencil_reverse ⟨hit,bare,overlap_upgrade bare ret dec⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAffineCut
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}

theorem affine_sym (h : Contact.Agree Q k x y) : Contact.Agree Q k y x :=
  fun t kt => (h t kt).symm


theorem affine_chain (h : Contact.Agree Q k x y) (g : Contact.Agree Q k y z) :
    Contact.Agree Q k x z :=
  fun t kt => (h t kt).trans (g t kt)


theorem affine_flip (diff : ¬ Contact.A Q k j) : ¬ Contact.A Q j k :=
  fun jk => diff (local_incidence jk)

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- A single pair of points distinguishes two directions. -/
theorem affine_gap (kk : Q k k) (jj : Q j j)
    (xy : Contact.Agree Q k x y) (miss : ¬ Contact.Agree Q j x y) :
    ¬ Contact.A Q k j := by
  intro kj
  obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) kk kj jj
  exact miss (fun t jt => xy t (local_incidence ((p.1.2.2 m t).mpr (local_incidence jt))))


omit live in
theorem affine_active (ee : Q e e) (off : ∀ t, Contact.A Q e t → ¬ Q k t)
    (diff : ¬ Contact.A Q k j) : ¬ (∀ t, Contact.A Q e t → ¬ Q j t) := by
  intro silent
  exact diff (.inr (fun ⟨_,kt,jt⟩ =>
    diff (.inl (bare_silent_meet bare ee silent off jt kt))))


theorem affine_separate (kk : Q k k) (jj : Q j j) (diff : ¬ Contact.A Q k j)
    (kx : Contact.Agree Q k x y) (jx : Contact.Agree Q j x y) :
    Contact.Row Q x y := by
  obtain ⟨_,ee,_,off⟩ := overlap_perpendicular bare live kk
  exact (stable_separation bare live ee kk off jj (affine_active bare ee off diff)).mpr
    ⟨fun no => no kx,fun no => no jx⟩


/-- Intersect two prescribed readings under double negation.
    Project when one is silent and look for a common contact otherwise. -/
theorem affine_cut (kk : Q k k) (jj : Q j j) (diff : ¬ Contact.A Q k j) (x y : X) :
    ¬ ¬ ∃ z, Contact.Agree Q k x z ∧ Contact.Agree Q j y z := by
  intro no
  have sym := bare_symmetric bare
  obtain ⟨o,_,_,zero,_⟩ := (bare k k k).mp kk
  have get {u v a b : X} (aa : Q a a) (bb : Q b b) (gap : ¬ Contact.A Q a b)
      (absent : ¬ ∃ z, Contact.Agree Q a u z ∧ Contact.Agree Q b v z) :
      ¬ (∀ t, Contact.A Q a t → ¬ Q u t) := by
    intro quiet
    obtain ⟨_,ee,back,off⟩ := overlap_perpendicular bare live aa
    apply stable_project bare live bb zero (affine_active bare ee off gap) v
    rintro ⟨z,ez,vz⟩
    exact absent ⟨z,fun t at' => ⟨fun ut => (quiet t at' ut).elim,
      fun zt => (pencil_quiet bare live ee back ez t at' zt).elim⟩,vz⟩
  apply get kk jj diff no
  intro t kt xt
  apply get (u:=y) (v:=x) jj kk (affine_flip diff) (fun ⟨z,s,r⟩ => no ⟨z,r,s⟩)
  intro u ju yu
  have tu : Contact.A Q t u := by
    right
    rintro ⟨z,tz,uz⟩
    exact no ⟨z,pencil_agree_hit bare live kk kt xt (sym _ _ tz),
      pencil_agree_hit bare live jj ju yu (sym _ _ uz)⟩
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym kk kt (sym _ _ xt)
  obtain ⟨_,_,q,n⟩ := overlap_reach live sym jj ju (sym _ _ yu)
  have ku := local_incidence ((p.1.2.2 m u).mpr (local_incidence tu))
  exact diff ((q.1.2.2 n k).mpr ku)


/-- Two parallel sides project to a common ordered pair. -/
theorem affine_box (kk : Q k k) (jj : Q j j) (diff : ¬ Contact.A Q k j)
    (ab : Contact.Agree Q k a b) (cd : Contact.Agree Q k c d)
    (ac : Contact.Agree Q j a c) (bd : Contact.Agree Q j b d) :
    ¬ ¬ ActiveLink Q a b c d := by
  intro no
  obtain ⟨e,ee,_,off⟩ := overlap_perpendicular bare live kk
  obtain ⟨o,_,_,zero,_⟩ := (bare k k k).mp kk
  have act := affine_active bare ee off diff
  apply stable_project bare live jj zero act a
  rintro ⟨p,ep,ap⟩
  apply stable_project bare live jj zero act b
  rintro ⟨q,eq,bq⟩
  have first : ActiveLink Q a b p q :=
    fun _ good => good e ee k k kk off j a b p q act ab ep eq ap bq
  have second : ActiveLink Q c d p q :=
    fun _ good => good e ee k k kk off j c d p q act cd ep eq
      (affine_chain (affine_sym ac) ap) (affine_chain (affine_sym bd) bq)
  exact no (active_join first (active_rev second))


/-- Exchange the middle points of a noncollinear rectangle. -/
theorem affine_swap (kk : Q k k) (jj : Q j j) (diff : ¬ Contact.A Q k j)
    (ab : Contact.Agree Q k a b) (ac : Contact.Agree Q j a c)
    (edge : ActiveLink Q a b c d) : ¬ ¬ ActiveLink Q a c b d := by
  intro no
  apply pencil_weak bare live kk edge ab
  intro cd
  apply (stable_sides bare live j edge).mp (fun h => h ac)
  intro bd
  exact affine_box bare live jj kk (affine_flip diff) ac bd ab cd no

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAffineLines
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- Every pair has a direction of agreement under double negation.
    With a contact at either end this direction exists outright. -/
theorem affine_line (hit : ∃ a b, Q a b) (x y : X) :
    ¬ ¬ ∃ k, Q k k ∧ Contact.Agree Q k x y := by
  intro no
  have left : Origin Q x := by
    intro t xt
    obtain ⟨k,kk,yx⟩ := pencil_common bare live y x t xt
    exact no ⟨k,kk,affine_sym yx⟩
  have right : Origin Q y := by
    intro t yt
    exact no (pencil_common bare live x y t yt)
  obtain ⟨e,_,ee,_⟩ := bare_unit bare hit
  exact no ⟨e,ee,fun t _ => ⟨fun xt => (left t xt).elim,fun yt => (right t yt).elim⟩⟩


theorem affine_other (kk : Q k k) : ∃ j, Q j j ∧ ¬ Contact.A Q k j := by
  obtain ⟨j,jj,off,_⟩ := overlap_perpendicular bare live kk
  exact ⟨j,jj,fun kj => off j kj jj⟩


/-- Separate the names of two rows from the displacement they name. -/
theorem affine_rename (hit : ∃ a b, Q a b) (ac : Contact.Row Q a c) (bd : Contact.Row Q b d) :
    ¬ ¬ ActiveLink Q a b c d := by
  intro no
  apply affine_line bare live hit a b
  rintro ⟨k,kk,ab⟩
  obtain ⟨_,jj,gap⟩ := affine_other bare live kk
  exact affine_box bare live kk jj gap ab
    (fun i ki => (ac i).symm.trans ((ab i ki).trans (bd i)))
    (fun i _ => ac i) (fun i _ => bd i) no


theorem affine_diagonals (hit : ∃ a b, Q a b) (ab : Contact.Row Q a b) (cd : Contact.Row Q c d) :
    ¬ ¬ ActiveLink Q a b c d := by
  intro no
  apply affine_line bare live hit a c
  rintro ⟨k,kk,ac⟩
  obtain ⟨_,jj,gap⟩ := affine_other bare live kk
  exact affine_box bare live jj kk (affine_flip gap)
    (fun i _ => ab i) (fun i _ => cd i) ac
    (fun i ki => (ab i).symm.trans ((ac i ki).trans (cd i))) no


omit live in
/-- Either the unit or a blank is outside the prescribed line. -/
theorem affine_outside (kk : Q k k) (x : X) :
    ¬ ¬ ∃ z, ¬ Contact.Agree Q k x z := by
  intro no
  obtain ⟨o,_,_,zero,_⟩ := (bare k k k).mp kk
  exact no ⟨k,fun xk => no ⟨o,fun xo =>
    zero k ((xo k (.inl am_refl)).mp ((xk k (.inl am_refl)).mpr kk))⟩⟩


/-- Joining a point outside a line to two distinct points on it
    produces two distinct directions. -/
theorem affine_fan (kk : Q k k) (ii : Q i i) (jj : Q j j)
    (xy : Contact.Agree Q k x y) (out : ¬ Contact.Agree Q k x z)
    (xz : Contact.Agree Q i x z) (yz : Contact.Agree Q j y z) (ne : ¬ Contact.Row Q x y) :
    ¬ Contact.A Q i j := by
  apply affine_gap bare live ii jj xz
  intro same
  have jk := affine_gap bare live jj kk same out
  exact ne (affine_separate bare live jj kk jk (affine_chain same (affine_sym yz)) xy)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAffineLift
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- A construction off the given line. The two equal displacements
    AB and CD have a common copy XZ. Factoring via E lets us compare
    the remaining sides using only transverse rectangles. -/
theorem affine_lift (kk : Q k k) (ss : Q s s) (tt : Q t t) (uu : Q u u) (vv : Q v v)
    (ks : ¬ Contact.A Q k s) (kt : ¬ Contact.A Q k t) (ku : ¬ Contact.A Q k u)
    (kv : ¬ Contact.A Q k v) (su : ¬ Contact.A Q s u) (sv : ¬ Contact.A Q s v)
    (tu : ¬ Contact.A Q t u) (tv : ¬ Contact.A Q t v) (uv : ¬ Contact.A Q u v)
    (ab : Contact.Agree Q k a b) (ac : Contact.Agree Q k a c)
    (ae : Contact.Agree Q s a e) (eb : Contact.Agree Q t e b)
    (link : ActiveLink Q a b c d) : ¬ ¬ ActiveLink Q a c b d := by
  intro no
  apply affine_cut bare live uu vv uv a c
  rintro ⟨x,ax,cx⟩
  apply affine_cut bare live kk uu ku x b
  rintro ⟨z,xz,bz⟩
  apply affine_box bare live kk uu ku ab xz ax bz
  intro abxz
  apply affine_box bare live uu kk (affine_flip ku) ax bz ab xz
  intro axbz
  apply pencil_weak bare live kk link ab
  intro cd
  apply affine_swap bare live kk vv kv cd cx (active_join (active_rev link) abxz)
  intro cxdz
  apply affine_cut bare live ss uu su x e
  rintro ⟨p,xp,ep⟩
  apply affine_box bare live ss uu su ae xp ax ep
  intro aexp
  apply affine_box bare live uu ss (affine_flip su) ax ep ae xp
  intro axep
  apply affine_cut bare live ss kk (affine_flip ks) c e
  rintro ⟨q,cq,eq⟩
  apply affine_box bare live ss kk (affine_flip ks) ae cq ac eq
  intro aecq
  apply affine_box bare live kk ss ks ac eq ae cq
  intro aceq
  apply affine_swap bare live ss vv sv cq cx (active_join (active_rev aecq) aexp)
  intro cxqp
  apply affine_swap bare live uu tt (affine_flip tu) ep eb (active_join (active_rev axep) axbz)
  intro ebpz
  apply pencil_weak bare live tt ebpz eb
  intro pz
  apply pencil_weak bare live vv cxqp cx
  intro qp
  have qpdz := active_join (active_rev cxqp) cxdz
  apply affine_swap bare live vv tt (affine_flip tv) (affine_sym qp) pz (projection_flip qpdz)
  intro pzqd
  apply affine_swap bare live tt kk (affine_flip kt) eb eq (active_join ebpz pzqd)
  intro eqbd
  exact no (active_join aceq eqbd)


/-- The four lines from E supply all directions required in the
    construction. Distinctness comes from the original four rows. -/
theorem affine_collinear (kk : Q k k) (ab : Contact.Agree Q k a b)
    (ac : Contact.Agree Q k a c) (ad : Contact.Agree Q k a d)
    (nac : ¬ Contact.Row Q a c)
    (nad : ¬ Contact.Row Q a d) (nbc : ¬ Contact.Row Q b c)
    (nbd : ¬ Contact.Row Q b d) (ncd : ¬ Contact.Row Q c d)
    (link : ActiveLink Q a b c d) : ¬ ¬ ActiveLink Q a c b d := by
  intro no
  have line := affine_line bare live ⟨k,k,kk⟩
  apply affine_outside bare kk a
  rintro ⟨e,out⟩
  apply line a e
  rintro ⟨s,ss,ae⟩
  apply line b e
  rintro ⟨t,tt,be⟩
  apply line c e
  rintro ⟨u,uu,ce⟩
  apply line d e
  rintro ⟨v,vv,de⟩
  have outB : ¬ Contact.Agree Q k b e := fun h => out (affine_chain ab h)
  have outC : ¬ Contact.Agree Q k c e := fun h => out (affine_chain ac h)
  have outD : ¬ Contact.Agree Q k d e := fun h => out (affine_chain ad h)
  exact affine_lift bare live kk ss tt uu vv
    (affine_flip (affine_gap bare live ss kk ae out))
    (affine_flip (affine_gap bare live tt kk be outB))
    (affine_flip (affine_gap bare live uu kk ce outC))
    (affine_flip (affine_gap bare live vv kk de outD))
    (affine_fan bare live kk ss uu ac out ae ce nac)
    (affine_fan bare live kk ss vv ad out ae de nad)
    (affine_fan bare live kk tt uu (affine_chain (affine_sym ab) ac) outB be ce nbc)
    (affine_fan bare live kk tt vv (affine_chain (affine_sym ab) ad) outB be de nbd)
    (affine_fan bare live kk uu vv (affine_chain (affine_sym ac) ad) outC ce de ncd)
    ab ac ae (affine_sym be) link no

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAffineExchange
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- Under reference-free return of entries, every parallelogram
    permits exchange of its two sides under double negation. -/
theorem affine_exchange (hit : ∃ a b, Q a b) (edge : ActiveLink Q a b c d) :
    ¬ ¬ ActiveLink Q a c b d := by
  intro no
  have nac : ¬ Contact.Row Q a c := fun h =>
    affine_diagonals bare live hit h (stable_cancel bare edge h) no
  have nbd : ¬ Contact.Row Q b d := fun h =>
    nac (stable_cancel bare (projection_flip edge) h)
  have ncd : ¬ Contact.Row Q c d := fun h =>
    affine_rename bare live hit ((projection_diagonal bare edge).mpr h) h no
  have nbc : ¬ Contact.Row Q b c := by
    intro bc
    apply affine_rename bare live hit (a:=a) am_refl (am_rev bc)
    intro acab
    apply affine_rename bare live hit (b:=d) (am_rev bc) am_refl
    intro cdbd
    exact no (active_join acab (active_join edge cdbd))
  have nad : ¬ Contact.Row Q a d := by
    intro ad
    apply affine_rename bare live hit (b:=c) ad am_refl
    intro acdc
    apply affine_rename bare live hit (a:=b) am_refl ad
    intro babd
    exact no (active_join acdc (active_join (active_rev (projection_flip edge)) babd))
  apply affine_line bare live hit a b
  rintro ⟨k,kk,ab⟩
  apply pencil_weak bare live kk edge ab
  intro cd
  apply affine_line bare live hit a c
  rintro ⟨j,jj,ac⟩
  have other : ¬ Contact.Agree Q k a c :=
    fun same => affine_collinear bare live kk ab same (affine_chain same cd)
      nac nad nbc nbd ncd edge no
  exact affine_swap bare live kk jj (affine_flip (affine_gap bare live jj kk ac other)) ab ac edge no


omit live in
/-- Finish a link into a blank by constructing the difference
    and identifying its entire output row. -/
theorem affine_end (zero : Origin Q o) (bt : Q b t) (nn : ¬ ¬ ActiveLink Q a b c o) :
    ActiveLink Q a b c o := by
  obtain ⟨d,l⟩ := projection_difference bare zero bt a
  have dc : Contact.Row Q d c := stable_row bare (fun no => nn (fun h =>
    no (projection_unique bare l h)))
  exact active_join l (projection_rename (active_rev l)
    (fun h => zero t ((h t).mpr bt)) dc am_refl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAffineSum
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- Replacing the chosen blank in the addition graph. -/
theorem affine_origin (hit : ∃ a b, Q a b) (zero : Origin Q o)
    (step : ∃ w, Origin Q w ∧ ActiveLink Q w a x y) : ¬ ¬ ActiveLink Q o a x y := by
  obtain ⟨w,blank,l⟩ := step
  have ow : Contact.Row Q o w :=
    fun t => ⟨fun ot => (zero t ot).elim,fun wt => (blank t wt).elim⟩
  exact fun no => affine_rename bare live hit (b:=a) ow am_refl (fun r => no (active_join r l))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAffineScale
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}

/-- The column partner returns every test in the same direction. -/
theorem affine_motion_read (m : Contact.Paired Q H G)
    (xu : H x u) (yv : H y v) (k : X) (h : Contact.Agree Q k x y) :
    Contact.Agree Q k u v := by
  intro t kt
  obtain ⟨b,bt⟩ := m.2.1.2.1 t
  exact (m.2.2 xu bt).symm.trans ((h b ((m.2.1.2.2 bt k).mpr kt)).trans (m.2.2 yv bt))


theorem affine_motion_row (m : Contact.Paired Q H G)
    (ax : H a x) (ay : H a y) : Contact.Row Q x y := by
  intro t
  obtain ⟨s,st⟩ := m.2.1.2.1 t
  exact (m.2.2 ax st).symm.trans (m.2.2 ay st)


/-- Every generating projection remains a projection with the
    same test directions. Output membership has to hold for all
    names at the first pair. -/
theorem affine_motion_images (m : Contact.Paired Q H G)
    (cu : H c u) (dv : H d v) (link : ActiveLink Q a b c d)
    (first : ∀ g h, H a g → H b h → ActiveLink Q x y g h) :
    ActiveLink Q x y u v := by
  let F := fun i j => ∀ g h, H i g → H j h → ActiveLink Q x y g h
  have same : F a b ↔ F c d := by
    apply link
    intro e ee f i fi off k r s p q act rs ep eq rp sq
    have edge {w z g h : X} (rw : H r w) (sz : H s z) (pg : H p g) (qh : H q h) :
        ActiveLink Q w z g h :=
      fun _ good => good e ee f i fi off k w z g h act (affine_motion_read m rw sz f rs)
        ((m.1.2.2 pg e).mp ep) ((m.1.2.2 qh e).mp eq)
        (affine_motion_read m rw pg k rp) (affine_motion_read m sz qh k sq)
    constructor
    · intro old g h pg qh
      obtain ⟨w,rw⟩ := m.1.1 r
      obtain ⟨z,sz⟩ := m.1.1 s
      exact active_join (old w z rw sz) (edge rw sz pg qh)
    intro old w z rw sz
    obtain ⟨g,pg⟩ := m.1.1 p
    obtain ⟨h,qh⟩ := m.1.1 q
    exact active_join (old g h pg qh) (active_rev (edge rw sz pg qh))
  exact same.mp first u v cu dv

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAffineCover
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

omit live in
/-- A difference ending at a blank lies on a unit direction.
    At either end of a generating edge, projecting a pair whose
    first point is blank puts the second on the projecting axis. -/
theorem affine_cover_difference (zero : Origin Q o) (yt : Q y t)
    (l : ActiveLink Q x y d o) : ∃ e, Q e e ∧ Contact.A Q e d := by
  let F := fun a b => Origin Q a → ∃ e, Q e e ∧ Contact.A Q e b
  have same : F y x ↔ F o d := by
    apply projection_flip l
    intro e ee f i fi off k r s p q act rs _ eq _ sq
    refine ⟨fun _ _ => ⟨e,ee,eq⟩,fun _ zr => ?_⟩
    have er : Contact.A Q e r := .inr (fun ⟨u,_,ru⟩ => zr u ru)
    have row := bare_project bare ee fi off act rs er eq sq
    exact ⟨e,ee,views_replace eq (am_rev row)⟩
  exact same.mp (fun zy => (zy t yt).elim) zero


/-- One live opposite is enough to cover the whole space.
    Write x as the difference of x minus k and the opposite of k. -/
theorem affine_cover_all (zero : Origin Q o) (kt : Q k t) (ni : Q n i)
    (opp : ActiveLink Q o k n o) (x : X) :
    ∃ e, Q e e ∧ Contact.A Q e x := by
  obtain ⟨d,l⟩ := projection_difference bare zero kt x
  have hit : ∃ a b, Q a b := ⟨k,t,kt⟩
  apply affine_cover_difference bare zero ni (x:=d)
  apply affine_end bare zero ni
  intro no
  apply affine_exchange bare live hit l
  intro xd
  exact affine_exchange bare live hit (active_join (projection_flip xd) opp) no


/-- Under the two entry equations, deciding support on the unit
    directions and deciding it on the whole space are equivalent.
    No comparison between two different directions is used as input. -/
theorem affine_status (hit : ∃ i j, Q i j) :
    (∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨ ∃ t, Q x t) ↔
    (∀ x, Origin Q x ∨ ∃ t, Q x t) := by
  refine ⟨?_,fun all _ x _ _ => all x⟩
  intro axes x
  obtain ⟨k,t,kt⟩ := hit
  obtain ⟨o,_,_,zero,_⟩ := (bare k k t).mp kt
  obtain ⟨n,opp,nz,_⟩ := projection_opposite bare zero kt
  obtain ⟨e,ee,en⟩ := affine_cover_difference bare zero kt opp
  obtain ⟨i,ni⟩ := (axes e n ee en).resolve_left nz
  obtain ⟨j,jj,jx⟩ := affine_cover_all bare live zero kt ni opp x
  exact axes j x jj jx


/-- At a blank subtrahend subtraction is the original row.
    Here arbitrary names of the two blanks are allowed. -/
theorem affine_blank (ee : Q e e) (ex : Contact.A Q e x) (xy : Contact.Row Q x y)
    (zero : Origin Q o) (blank : Origin Q w) : ActiveLink Q x o y w := by
  obtain ⟨f,ff,off,back⟩ := overlap_perpendicular bare live ee
  exact fun _ good => good e ee f f ff off e x o y w (fun no => no e (.inl am_refl) ee)
    (fun t ft => ⟨fun xt => (pencil_quiet bare live ee back ex t ft xt).elim,
      fun ot => (zero t ot).elim⟩)
    (views_replace ex xy) (.inr (fun ⟨i,_,wi⟩ => blank i wi))
    (fun t _ => xy t)
    (fun t _ => ⟨fun ot => (zero t ot).elim,fun wt => (blank t wt).elim⟩)

variable (hit : ∃ i j, Q i j) (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include hit total

theorem affine_cover (x : X) : ∃ e, Q e e ∧ Contact.A Q e x := by
  rcases total x with zero|⟨t,xt⟩
  · obtain ⟨e,_,ee,_⟩ := bare_unit bare hit
    exact ⟨e,ee,.inr (fun ⟨i,_,xi⟩ => zero i xi)⟩
  obtain ⟨e,ee,dir⟩ := pencil_cover bare live xt
  exact ⟨e,ee,(dir x).mpr (.inl am_refl)⟩


theorem affine_difference (zero : Origin Q o) (x y : X) :
    ∃ d, ActiveLink Q x y d o := by
  rcases total y with blank|⟨t,yt⟩
  · obtain ⟨_,ee,ex⟩ := affine_cover bare live hit total x
    exact ⟨x,affine_blank bare live ee ex am_refl blank zero⟩
  exact projection_difference bare zero yt x


/-- With support settled, double negation may be removed from
    links on arbitrary pairs, including four blank endpoints. -/
theorem affine_exact (nn : ¬ ¬ ActiveLink Q a b c d) : ActiveLink Q a b c d := by
  obtain ⟨i,j,ij⟩ := hit
  have someHit : ∃ a b, Q a b := ⟨i,j,ij⟩
  obtain ⟨o,_,_,zero,_⟩ := (bare i i j).mp ij
  have go {r s u v h : X} (sh : Q s h) (weak : ¬ ¬ ActiveLink Q r s u v) :
      ActiveLink Q r s u v := by
    obtain ⟨_,l⟩ := projection_difference bare zero sh r
    obtain ⟨_,g⟩ := affine_difference bare live someHit total zero u v
    have cmp := projection_compare bare zero zero sh l g
    exact cmp.mpr (stable_row bare (fun no => weak (fun t => no (cmp.mp t))))
  rcases total b with zb|⟨_,bt⟩
  · rcases total d with zd|⟨_,dt⟩
    · obtain ⟨_,ee,ea⟩ := affine_cover bare live someHit total a
      have bd : Contact.Row Q b d :=
        fun i => ⟨fun bi => (zb i bi).elim,fun di => (zd i di).elim⟩
      have ac := stable_row bare (x:=a) (y:=c) (fun no =>
        nn (fun l => no (stable_cancel bare (projection_flip l) bd)))
      exact affine_blank bare live ee ea ac zb zd
    exact active_rev (go dt (fun no => nn (fun l => no (active_rev l))))
  exact go bt nn


theorem affine_interchange (l : ActiveLink Q a b c d) : ActiveLink Q a c b d :=
  affine_exact bare live hit total (affine_exchange bare live hit l)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAffineGroup
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live
variable (hit : ∃ i j, Q i j) (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include hit total

/-- Construct x+y by subtracting the opposite of x from y. -/
theorem affine_total (zero : Origin Q o) (a x : X) :
    ∃ y, ActiveLink Q o a x y := by
  obtain ⟨n,opp⟩ := affine_difference bare live hit total zero o a
  obtain ⟨y,sub⟩ := affine_difference bare live hit total zero x n
  exact ⟨y,active_join opp (active_rev (affine_interchange bare live hit total sub))⟩


/-- Both forward and reverse agreement hold at every direction. -/
theorem affine_direction :
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    ∀ a x y u v k, add a x u → add a y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v) := by
  rintro add a x y u v k ⟨o,zero,l⟩ second
  have r := affine_exact bare live hit total (affine_origin bare live hit zero second)
  have edge := affine_interchange bare live hit total (active_join (active_rev l) r)
  exact pencil_agreement_all bare live (fun _ a _ _ => total a) k edge


/-- For a given difference, its silence is an exact test of agreement.
    This gives stability of agreement and then of individual entries. -/
theorem affine_agree (k : X) (nn : ¬ ¬ Contact.Agree Q k x y) : Contact.Agree Q k x y := by
  obtain ⟨i,j,ij⟩ := hit
  obtain ⟨o,_,_,zero,_⟩ := (bare i i j).mp ij
  obtain ⟨_,l⟩ := affine_difference bare live ⟨i,j,ij⟩ total zero x y
  have quiet := (stable_difference bare live k zero l).mp nn
  exact (pencil_agreement_all bare live (fun _ a _ _ => total a) k l).mpr
    (fun t kt => ⟨fun h => (quiet t kt h).elim,fun ot => (zero t ot).elim⟩)


theorem affine_contact (nn : ¬ ¬ Q x y) : Q x y := by
  rcases total y with blank|⟨z,yz⟩
  · exact (nn (fun xy => blank x (bare_symmetric bare x y xy))).elim
  have zy := bare_symmetric bare y z yz
  have eq := affine_agree (x:=x) (y:=z) bare live hit total y
    (fun no => nn (fun xy => no (bare_meeting_reading bare xy zy)))
  exact (eq y (.inl am_refl)).mpr zy

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAffineMeasure
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- The unit law for a proposed factor is exactly its support test.
    The second equivalence then gives multiplication at every point. -/
theorem affine_factor (ee : Q e e) (ea : Contact.A Q e a) :
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    (mul a e a ↔ Origin Q a ∨ ∃ t, Q a t) ∧
    (mul a e a ↔ ∀ x, ∃ y, mul a x y) := by
  intro mul
  have classify {x y : X} (h : mul a x y) : Origin Q a ∨ ∃ t, Q a t := by
    rcases h with ⟨blank,_⟩|⟨R,r,name,_⟩
    · exact .inl blank
    obtain ⟨t,_,rt⟩ := overlap_hit (bare_symmetric bare) ee r
    exact .inr ⟨t,(name t).mp rt⟩
  have unit : Origin Q a ∨ (∃ t, Q a t) → mul a e a := by
    rintro (zero|present)
    · exact .inl ⟨zero,zero⟩
    obtain ⟨R,r,name,_⟩ := pencil_transport bare ret ee ea present
    exact .inr ⟨R,r,name,name⟩
  refine ⟨⟨classify,unit⟩,?_,?_⟩
  · intro h x
    rcases classify h with zero|⟨i,ai⟩
    · exact ⟨a,.inl ⟨zero,zero⟩⟩
    obtain ⟨y,xy,_⟩ := (pencil_inverse bare ret ee ea ai).1 x
    exact ⟨y,xy⟩
  intro all
  obtain ⟨_,prod⟩ := all e
  exact unit (classify prod)


/-- Evaluating the scalar pairing against the unit is precisely
    projection onto its direction by agreement of readings. -/
theorem affine_value (ee : Q e e) (x z : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    value x e z ↔ Contact.A Q e z ∧ Contact.Agree Q e x z := by
  intro value
  have sym := bare_symmetric bare
  constructor
  · rintro ⟨ez,same⟩
    have read {a b : X} (h : ∀ R, SameViews Q R → (R e a ↔ R e b))
        (t : X) (et : Contact.A Q e t) (at' : Q a t) : Q b t := by
      obtain ⟨R,r,name,_⟩ := pencil_transport bare ret ee et ⟨a,sym _ _ at'⟩
      exact sym _ _ ((name b).mp ((h R r).mp ((name a).mpr (sym _ _ at'))))
    exact ⟨ez,fun t et => ⟨read same t et,read (fun R r => (same R r).symm) t et⟩⟩
  rintro ⟨ez,equal⟩
  refine ⟨ez,?_⟩
  intro R r
  have p := views_paired sym r
  obtain ⟨t,name⟩ := p.1.1 e
  have et := (p.1.2.2 name e).mp (.inl am_refl)
  exact ⟨fun h => (name z).mpr (sym _ _ ((equal t et).mp (sym _ _ ((name x).mp h)))),
         fun h => (name x).mpr (sym _ _ ((equal t et).mpr (sym _ _ ((name z).mp h))))⟩


/-- Geometric and arithmetic content of the remaining test at a single
    unit. Either implication is proved before invoking a solution. -/
theorem affine_axis (ee : Q e e) :
    (let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
     (∀ a, Contact.A Q e a → mul a e a) ∧
     (∀ k, Q k k → ∃ z, Contact.A Q e z ∧ Contact.Agree Q e k z)) ↔
    (∀ k, Q k k → (∃ R, SameViews Q R ∧ R k e) ∨ ¬ ∃ R, SameViews Q R ∧ R k e) := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  constructor
  · rintro ⟨unit,proj⟩ k kk
    obtain ⟨z,ez,kz⟩ := proj k kk
    rcases (affine_factor bare ret ee ez).1.mp (unit z ez) with zero|⟨t,zt⟩
    · right
      intro h
      obtain ⟨a,ka,ea⟩ := (pencil_visible bare ret kk e).mpr h
      obtain ⟨b,eb,kb⟩ := pencil_reciprocal bare live kk ka ea
      exact zero b ((kz b eb).mp kb)
    obtain ⟨b,eb,zb⟩ := pencil_move_hit bare live ee ez zt (.inl am_refl) ee
    exact .inl ((pencil_visible bare ret kk e).mp
      (pencil_reciprocal bare live ee eb ((kz b eb).mpr zb)))
  intro tests
  have test : ∀ k, Q k k →
      (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a := by
    intro k kk
    rcases tests k kk with yes|no
    · exact .inr ((pencil_visible bare ret kk e).mpr yes)
    exact .inl (fun a ka ea => no ((pencil_visible bare ret kk e).mp ⟨a,ka,ea⟩))
  have read := pencil_all bare live ee test ee
  constructor
  · intro a ea
    apply (affine_factor bare ret ee ea).1.mpr
    rcases read a with quiet|⟨t,_,at'⟩
    · left
      intro t at'
      obtain ⟨b,eb,ab⟩ := pencil_move_hit bare live ee ea at' (.inl am_refl) ee
      exact quiet b eb ab
    exact .inr ⟨t,at'⟩
  intro k _
  rcases read k with quiet|⟨t,et,kt⟩
  · obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
    exact ⟨o,.inr (fun ⟨i,_,oi⟩ => zero i oi),
      fun t et => ⟨fun kt => (quiet t et kt).elim,fun ot => (zero t ot).elim⟩⟩
  obtain ⟨z,ez,zt,_⟩ := overlap_represent sym live ee et kt
  exact ⟨z,ez,pencil_agree_hit bare live ee et kt zt⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAffineReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}

/-- Acting at the unit, restricted to the unit axes, suffices
    to classify every row in the ambient geometry. -/
theorem affine_all_units (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∀ e, Q e e →
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    ∀ a, Contact.A Q e a → mul a e a) ↔
    (∀ x, Origin Q x ∨ ∃ t, Q x t) := by
  obtain ⟨hit,bare,ret⟩ := entries
  have live := overlap_uniform_of_entry (bare_symmetric bare) ret
  apply Iff.trans _ (affine_status bare live hit)
  exact ⟨fun unit e a ee ea => (affine_factor bare ret ee ea).1.mp (unit e ee a ea),
    fun dec e ee a ea => (affine_factor bare ret ee ea).1.mpr (dec e a ee ea)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPolarRead
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

omit ret in
/-- Transposition acts on the very same comparison family. -/
theorem polar_adj (r : SameViews Q R) : SameViews Q (fun a b => R b a) := by
  have sym := bare_symmetric bare
  exact views_reverse (views_congr (views_reverse (views_transpose r))
    (fun a b => ⟨sym b a,sym a b⟩))


omit ret in
theorem polar_quiet (zero : Origin Q x) (r : SameViews Q R) : ¬ R x y := by
  obtain ⟨t,ty⟩ := (views_paired (bare_symmetric bare) r).2.1.2.1 y
  exact fun h => zero t ((ty x).mpr h)


/-- The indicated row of every comparison reads precisely one direction. -/
theorem polar_read (ee : Q e i) (x y : X) :
    (∀ R, SameViews Q R → (R e x ↔ R e y)) ↔ Contact.Agree Q e x y := by
  have sym := bare_symmetric bare
  constructor
  · intro same
    have read {a b : X} (h : ∀ R, SameViews Q R → (R e a ↔ R e b))
        (t : X) (et : Contact.A Q e t) (at' : Q a t) : Q b t := by
      obtain ⟨R,r,name,_⟩ := pencil_transport bare ret ee et ⟨a,sym _ _ at'⟩
      exact sym _ _ ((name b).mp ((h R r).mp ((name a).mpr (sym _ _ at'))))
    exact fun t et => ⟨read same t et,read (fun R r => (same R r).symm) t et⟩
  intro equal R r
  have p := views_paired sym r
  obtain ⟨t,name⟩ := p.1.1 e
  have et := (p.1.2.2 name e).mp (.inl am_refl)
  exact ⟨fun h => (name y).mpr (sym _ _ ((equal t et).mp (sym _ _ ((name x).mp h)))),
         fun h => (name x).mpr (sym _ _ ((equal t et).mpr (sym _ _ ((name y).mp h))))⟩


/-- A row is detectable on the diagonal exactly when it has a contact. -/
theorem polar_diagonal_hit (x : X) :
    (∃ R, SameViews Q R ∧ R x x) ↔ ∃ t, Q x t := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  constructor
  · rintro ⟨R,r,rx⟩
    obtain ⟨t,tx⟩ := (views_paired sym r).2.1.2.1 x
    exact ⟨t,(tx x).mpr rx⟩
  rintro ⟨t,xt⟩
  obtain ⟨g,gg,dir⟩ := pencil_cover bare live xt
  exact (pencil_visible bare ret xt x).mp
    (pencil_move_hit bare live gg ((dir x).mpr (.inl am_refl)) xt ((dir g).mp (.inl am_refl)) gg)


/-- Arbitrary entries have values under double negation. This supplies
    intermediate witnesses only when proving a stable conclusion. -/
theorem polar_possible (ee : Q e e) (x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ¬ ¬ ∃ z, value x y z := by
  intro value no
  obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
  apply no
  refine ⟨o,(pencil_level_zero (bare_symmetric bare) zero e x y).mp ?_⟩
  rintro ⟨R,r,rx⟩
  obtain ⟨z,v,_⟩ := pencil_positive_value bare ret ee r rx
  exact no ⟨z,v⟩

variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

/-- In contrast to general entries, diagonal values are obtained
    directly from the status of their input. -/
theorem polar_norm (ee : Q e e) (x : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∃ z, value x x z ∧ (Origin Q z ↔ Origin Q x) := by
  intro value
  have sym := bare_symmetric bare
  rcases total x with blank|present
  · exact ⟨x,(pencil_level_zero sym blank e x x).mp
      (fun ⟨_,r,h⟩ => polar_quiet bare blank r h),Iff.rfl⟩
  obtain ⟨R,r,rx⟩ := (polar_diagonal_hit bare ret x).mpr present
  obtain ⟨z,v,rz,_⟩ := pencil_positive_value bare ret ee r rx
  exact ⟨z,v,fun zero => (polar_quiet bare zero (polar_adj bare r) rz).elim,
    fun zero => (polar_quiet bare zero r rx).elim⟩


theorem polar_stable (hit : ∃ i j, Q i j) (r : SameViews Q R)
    (nn : ¬ ¬ R x y) : R x y := by
  have sym := bare_symmetric bare
  obtain ⟨a,xa⟩ := (views_paired sym r).1.1 x
  exact (xa y).mpr (affine_contact bare (overlap_uniform_of_entry sym ret) hit total
    (fun no => nn (fun h => no ((xa y).mp h))))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPolarAxis
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live
variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

/-- Two independent additions preserve a common reading. -/
theorem polar_agree_sum (hit : ∃ i j, Q i j) (zero : Origin Q o)
    (xy : ActiveLink Q o x y z) (ab : ActiveLink Q o a b c)
    (xa : Contact.Agree Q k x a) (yb : Contact.Agree Q k y b) :
    Contact.Agree Q k z c := by
  obtain ⟨d,xb⟩ := affine_total bare live hit total zero x b
  have read := affine_direction bare live hit total
  exact affine_chain ((read x y b z d k ⟨o,zero,xy⟩ ⟨o,zero,xb⟩).mp yb)
    ((read b x a d c k ⟨o,zero,affine_interchange bare live hit total xb⟩ ⟨o,zero,affine_interchange bare live hit total ab⟩).mp xa)


/-- The polar direction is constant on each translate of the axis.
    In particular both sums and differences stay on the axis. -/
theorem polar_axis_link (ee : Q e e) (l : ActiveLink Q a b c d)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (ec : Contact.A Q e c) :
    Contact.A Q e d := by
  obtain ⟨f,ff,_,back⟩ := overlap_perpendicular bare live ee
  have axis := overlap_polar bare (pencil_axis live (fun _ a _ _ => total a)) ff ee back
  have same : Contact.Agree Q f a b := fun t ft =>
    ⟨fun h => ((axis a).mp ea t ft h).elim,fun h => ((axis b).mp eb t ft h).elim⟩
  have read := (pencil_agreement_all bare live (fun _ a _ _ => total a) f l).mp same
  exact (axis d).mpr (fun t ft h => (axis c).mp ec t ft ((read t ft).mpr h))


omit bare live total in
theorem polar_zero_axis (zero : Origin Q o) (e : X) : Contact.A Q e o :=
  .inr (fun ⟨i,_,oi⟩ => zero i oi)


theorem polar_axis_sum (ee : Q e e) (zero : Origin Q o)
    (xy : ActiveLink Q o x y z) (ex : Contact.A Q e x) (ey : Contact.A Q e y) :
    Contact.A Q e z :=
  polar_axis_link bare live total ee xy (polar_zero_axis zero e) ex ey


omit total in
/-- If the two references share a test, it is possible to move
    any point to the direction of the test preserving either reading. -/
theorem polar_project (zero : Origin Q o) (kt : Q k t) (x : X) :
    ¬ ¬ ∃ p, Contact.A Q t p ∧ Contact.Agree Q k x p := by
  obtain ⟨j,jj,dir⟩ := pencil_cover bare live kt
  have active : ¬ (∀ a, Contact.A Q t a → ¬ Q j a) := by
    intro silent
    exact pencil_miss bare live jj silent (.inl am_refl)
      ((dir k).mpr (.inl am_refl)) (bare_symmetric bare _ _ kt)
  intro no
  apply stable_project bare live jj zero active x
  rintro ⟨p,tp,xp⟩
  exact no ⟨p,tp,fun a ka => xp a ((dir a).mpr ka)⟩


omit live in
/-- Stability of a whole matching cell, from stability of each entry. -/
theorem polar_match (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
    (hit : ∃ i j, Q i j)
    (nn : ¬ ¬ (∀ R, SameViews Q R → (R k x ↔ R e a))) :
    ∀ R, SameViews Q R → (R k x ↔ R e a) := by
  intro R r
  exact ⟨fun rx => polar_stable bare ret total hit r
    (fun no => nn (fun v => no ((v R r).mp rx))),
    fun ra => polar_stable bare ret total hit r
    (fun no => nn (fun v => no ((v R r).mpr ra)))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPolarBridge
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret
variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

omit ret total in
theorem polar_across (kt : Q k t) (et : Q e t) (tp : Contact.A Q t p) :
    ∀ R, SameViews Q R → (R k p ↔ R e p) := by
  intro R r
  obtain ⟨b,pb⟩ := (views_paired (bare_symmetric bare) r).2.1.2.1 p
  have tb := ((views_paired (bare_symmetric bare) r).2.1.2.2 pb t).mpr tp
  exact (pb k).symm.trans ((bare_meeting_reading bare kt et b tb).trans (pb e))


/-- With a common test, move both additions to its direction.
    The points on the intermediate axis need only exist under
    double negation because the comparison to be proved is stable. -/
theorem polar_shared (zero : Origin Q o) (kt : Q k t) (et : Q e t)
    (xy : ActiveLink Q o x y z) (ab : ActiveLink Q o a b c)
    (xa : ∀ R, SameViews Q R → (R k x ↔ R e a))
    (yb : ∀ R, SameViews Q R → (R k y ↔ R e b)) :
    ∀ R, SameViews Q R → (R k z ↔ R e c) := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have hit : ∃ i j, Q i j := ⟨k,t,kt⟩
  apply polar_match bare total ret hit
  intro no
  apply polar_project bare live zero kt x
  rintro ⟨p,tp,xp⟩
  apply polar_project bare live zero kt y
  rintro ⟨q,tq,yq⟩
  obtain ⟨g,gg,dir⟩ := pencil_cover bare live (sym _ _ kt)
  obtain ⟨u,pq⟩ := affine_total bare live hit total zero p q
  have tu := (dir u).mp (polar_axis_sum bare live total gg zero pq
    ((dir p).mpr tp) ((dir q).mpr tq))
  have move {w a p : X} (h : ∀ R, SameViews Q R → (R k w ↔ R e a))
      (wp : Contact.Agree Q k w p) (tp : Contact.A Q t p) : Contact.Agree Q e a p :=
    (polar_read bare ret et a p).mp (fun R r => (h R r).symm.trans
      (((polar_read bare ret kt w p).mpr wp R r).trans (polar_across bare kt et tp R r)))
  have zu := polar_agree_sum bare live total hit zero xy pq xp yq
  have cu := polar_agree_sum bare live total hit zero ab pq (move xa xp tp) (move yb yq tq)
  exact no (fun R r => ((polar_read bare ret kt z u).mpr zu R r).trans
    ((polar_across bare kt et tu R r).trans ((polar_read bare ret et c u).mpr cu R r).symm))


/-- Live references either share a test, or a perpendicular
    intermediate reference shares tests with both under double negation. -/
theorem polar_transfer (zero : Origin Q o) (ee : Q e e) (ki : Q k i)
    (xy : ActiveLink Q o x y z) (ab : ActiveLink Q o a b c)
    (xa : ∀ R, SameViews Q R → (R k x ↔ R e a))
    (yb : ∀ R, SameViews Q R → (R k y ↔ R e b)) :
    ∀ R, SameViews Q R → (R k z ↔ R e c) := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  apply polar_match bare total ret ⟨e,e,ee⟩
  intro no
  have ek : Contact.A Q e k := .inr (fun ⟨_,et,kt⟩ =>
    no (polar_shared bare ret total zero kt et xy ab xa yb))
  obtain ⟨f,ff,off,_⟩ := overlap_perpendicular bare live ee
  have diff : ¬ Contact.A Q e f := fun ef => off f ef ff
  apply diff
  right
  rintro ⟨t,et,ft⟩
  obtain ⟨_,_,m,h⟩ := overlap_reach live sym ee ek ki
  apply diff
  refine local_incidence ((m.1.2.2 h f).mpr (local_incidence (Or.inr ?_)))
  rintro ⟨j,kj,fj⟩
  apply polar_possible bare ret ff x k
  rintro ⟨p,_,px⟩
  apply polar_possible bare ret ff y k
  rintro ⟨q,_,qy⟩
  obtain ⟨u,pq⟩ := affine_total bare live ⟨e,e,ee⟩ total zero p q
  have first := polar_shared bare ret total zero kj fj xy pq px qy
  have last := polar_shared bare ret total zero ft et pq ab
    (fun R r => (px R r).symm.trans (xa R r)) (fun R r => (qy R r).symm.trans (yb R r))
  exact no (fun R r => (first R r).trans (last R r))


/-- Additivity in the point argument, including a blank reference. -/
theorem polar_first (zero : Origin Q o) (ee : Q e e) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∀ k x y z a b c, ActiveLink Q o x y z → ActiveLink Q o a b c →
      value x k a → value y k b → value z k c := by
  intro value k x y z a b c xy ab xa yb
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  refine ⟨polar_axis_sum bare live total ee zero ab xa.1 yb.1,?_⟩
  rcases total k with blank|⟨i,ki⟩
  · have empty {u d : X} (h : value u k d) : Contact.Agree Q e d o :=
      (polar_read bare ret ee d o).mp (fun R r =>
        ⟨fun rd => (polar_quiet bare blank r ((h.2 R r).mpr rd)).elim,
         fun ro => (polar_quiet bare zero (polar_adj bare r) ro).elim⟩)
    have co := polar_agree_sum bare live total ⟨e,e,ee⟩ zero ab
      (z:=c) (c:=o) (fun _ _ => Iff.rfl) (empty xa) (empty yb)
    exact fun R r => ⟨fun h => (polar_quiet bare blank r h).elim,
      fun h => (polar_quiet bare zero (polar_adj bare r)
        (((polar_read bare ret ee c o).mpr co R r).mp h)).elim⟩
  exact polar_transfer bare ret total zero ee ki xy ab xa.2 yb.2

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPolarPair
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret
variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

/-- Carry a scalar to another unit direction without choosing a map
    between the two axes. A single nonempty cell pins the transfer. -/
theorem polar_represent (ee : Q e e) (ff : Q f f) (ea : Contact.A Q e a) :
    ∃ b, Contact.A Q f b ∧ ∀ R, SameViews Q R → (R f b ↔ R e a) := by
  rcases total a with zero|⟨i,ai⟩
  · exact ⟨a,polar_zero_axis zero f,fun _ r =>
      ⟨fun h => (polar_quiet bare zero (polar_adj bare r) h).elim,
       fun h => (polar_quiet bare zero (polar_adj bare r) h).elim⟩⟩
  obtain ⟨R,r,ra⟩ := pencil_scalar_hit bare ret ee ea ai
  obtain ⟨b,fb,rb⟩ := overlap_hit (bare_symmetric bare) ff r
  exact ⟨b,fb,fun _ s =>
    ⟨fun sb => (pencil_cell_unique bare ret r s rb sb e a).mp ra,
     fun sa => (pencil_cell_unique bare ret r s ra sa f b).mp rb⟩⟩


omit total in
theorem polar_orthogonal (ff : Q f f)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) (r : SameViews Q R) : ¬ R a b := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have p := views_paired sym r
  obtain ⟨u,au⟩ := p.1.1 a
  exact fun h => pencil_miss bare live ff off ((p.1.2.2 au e).mp ea) fb ((au b).mp h)


/-- Realize two scalars and their sum using one point, evaluated on
    two perpendicular units and their sum. Only first-slot additivity
    enters this construction. -/
theorem polar_pair (zero : Origin Q o) (ee : Q e e) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∀ a b c, Contact.A Q e a → Contact.A Q e b → ActiveLink Q o a b c →
      ∃ f h d, ActiveLink Q o e f h ∧ value d e a ∧ value d f b ∧ value d h c := by
  intro value a b c ea eb ab
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  obtain ⟨f,ff,off,back⟩ := overlap_perpendicular bare live ee
  obtain ⟨q,fq,qb⟩ := polar_represent bare ret total ee ff eb
  obtain ⟨h,ef⟩ := affine_total bare live ⟨e,e,ee⟩ total zero e f
  obtain ⟨d,aq⟩ := affine_total bare live ⟨e,e,ee⟩ total zero a q
  have first := polar_first bare ret total zero ee
  have ae : value a e a := ⟨ea,fun _ _ => Iff.rfl⟩
  have qf : value q f b := ⟨eb,qb⟩
  have qe := (pencil_level_zero sym zero e q e).mp
    (fun ⟨_,r,h⟩ => polar_orthogonal bare ret ff off (.inl am_refl) fq r h)
  have af := (pencil_level_zero sym zero e a f).mp
    (fun ⟨_,r,h⟩ => polar_orthogonal bare ret ee back (.inl am_refl) ea r h)
  have right (x : X) : ActiveLink Q o x o x := fun _ _ => Iff.rfl
  have left (x : X) := affine_interchange bare live ⟨e,e,ee⟩ total (right x)
  refine ⟨f,h,d,ef,first e a q d a o a aq (right a) ae qe,
    first f a q d o b b aq (left b) af qf,?_⟩
  have ha : value a h a := by
    have ah : Contact.Agree Q e e h := by
      have quiet : Contact.Agree Q e o f := fun t et =>
        ⟨fun ot => (zero t ot).elim,fun ft => (off t et ft).elim⟩
      exact (affine_direction bare live ⟨e,e,ee⟩ total e o f e h e
        ⟨o,zero,right e⟩ ⟨o,zero,ef⟩).mp quiet
    have eq : ∀ R, SameViews Q R → (R e a ↔ R h a) := by
      intro R r
      obtain ⟨t,ta⟩ := (views_paired sym r).2.1.2.1 a
      exact (ta e).symm.trans ((ah t (((views_paired sym r).2.1.2.2 ta e).mpr ea)).trans (ta h))
    exact ⟨ea,fun _ r => (eq _ r).symm⟩
  have hq : value q h b := by
    have quiet : Contact.Agree Q f o e := fun t ft =>
      ⟨fun ot => (zero t ot).elim,fun et => (back t ft et).elim⟩
    have fh := (affine_direction bare live ⟨e,e,ee⟩ total f o e f h f
      ⟨o,zero,right f⟩ ⟨o,zero,affine_interchange bare live ⟨e,e,ee⟩ total ef⟩).mp quiet
    refine ⟨eb,?_⟩
    intro R r
    obtain ⟨t,tq⟩ := (views_paired sym r).2.1.2.1 q
    exact (tq h).symm.trans (((fh t (((views_paired sym r).2.1.2.2 tq f).mpr fq)).symm).trans
      ((tq f).trans (qb R r)))
  exact first h a q d a b c aq ab ha hq


/-- Transpose the two readings, add in the first slot on both
    sides of the comparison, then transpose back. This avoids
    postulating linearity of conjugation. -/
theorem polar_second (zero : Origin Q o) (ee : Q e e) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∀ k x y z a b c, ActiveLink Q o x y z → ActiveLink Q o a b c →
      value k x a → value k y b → value k z c := by
  intro value k x y z a b c xy ab xa yb
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  obtain ⟨f,h,d,ef,de,df,dh⟩ := polar_pair bare ret total zero ee a b c xa.1 yb.1 ab
  refine ⟨dh.1,polar_match bare total ret ⟨e,e,ee⟩ ?_⟩
  intro no
  apply polar_possible bare ret ee x k
  rintro ⟨u,xu⟩
  apply polar_possible bare ret ee y k
  rintro ⟨v,yv⟩
  obtain ⟨w,uv⟩ := affine_total bare live ⟨e,e,ee⟩ total zero u v
  have flip {i j p t : X} (a : value k i p) (b : value d j p)
      (c : value i k t) : value j d t :=
    ⟨c.1,fun _ r => (b.2 _ (polar_adj bare r)).trans
      (((a.2 _ (polar_adj bare r)).symm).trans (c.2 _ r))⟩
  have first := polar_first bare ret total zero ee
  have zw := first k x y z u v w xy uv xu yv
  have hw := first d e f h u v w ef uv (flip xa de xu) (flip yb df yv)
  exact no (fun R r => (zw.2 _ (polar_adj bare r)).trans
    ((hw.2 _ (polar_adj bare r)).symm.trans (dh.2 R r)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPolarCross
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret
variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

/-- Subtract the two diagonal entries from the diagonal of the sum.
    The resulting row works simultaneously for every representation of
    both mixed entries. Neither mixed entry is required to exist. -/
theorem polar_cross (zero : Origin Q o) (ee : Q e e) (x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∃ h, Contact.A Q e h ∧ ∀ z w, value x y z → value y x w → ActiveLink Q o z w h := by
  intro value
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have hit : ∃ i j, Q i j := ⟨e,e,ee⟩
  have swap {i j k l : X} (h : ActiveLink Q i j k l) :=
    affine_interchange bare live hit total h
  obtain ⟨p,xy⟩ := affine_total bare live hit total zero x y
  obtain ⟨a,xx,_⟩ := polar_norm bare ret total ee x
  obtain ⟨b,yy,_⟩ := polar_norm bare ret total ee y
  obtain ⟨n,pp,_⟩ := polar_norm bare ret total ee p
  obtain ⟨d,nd⟩ := affine_difference bare live hit total zero n a
  obtain ⟨h,dh⟩ := affine_difference bare live hit total zero d b
  have ad := active_rev (projection_flip nd)
  have bh := active_rev (projection_flip dh)
  have axis {i j l : X} (ij : ActiveLink Q o i j l)
      (ei : Contact.A Q e i) (el : Contact.A Q e l) :=
    polar_axis_link bare live total ee (active_rev (swap ij)) ei el
      (polar_zero_axis zero e)
  have ed := axis (swap ad) xx.1 pp.1
  refine ⟨h,axis (swap bh) yy.1 ed,?_⟩
  intro z w zx wy
  obtain ⟨u,aw⟩ := affine_total bare live hit total zero a w
  obtain ⟨v,zb⟩ := affine_total bare live hit total zero z b
  obtain ⟨r,ur⟩ := affine_total bare live hit total zero u v
  have first := polar_first bare ret total zero ee
  have pr := polar_second bare ret total zero ee p x y p u v r xy ur
    (first x x y p a w u xy aw xx wy) (first y x y p z b v xy zb zx yy)
  have rn := pencil_value_unique bare ret ee p p r n pr pp
  have un := active_join ur (affine_exact bare live hit total (affine_rename bare live hit am_refl rn))
  have wd := swap (active_join (active_rev aw) (swap ad))
  have wo := swap (active_join wd (active_rev (swap un)))
  have hz := swap (active_join (active_rev (swap bh)) (swap zb))
  exact swap (projection_flip (active_join wo (active_rev hz)))


/-- Orthogonal nonblank inputs cannot have opposite squared norms. -/
theorem polar_nonnull (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t) (ex : Contact.A Q e x)
    (neg : ActiveLink Q o e n o) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ¬ value x x n := by
  intro value xx
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have hit : ∃ i j, Q i j := ⟨e,e,ee⟩
  have xf := (pencil_level_zero sym zero e x f).mp
    (fun ⟨_,r,h⟩ => polar_orthogonal bare ret ff off ex (.inl am_refl) (polar_adj bare r) h)
  have fx := (pencil_level_zero sym zero e f x).mp
    (fun ⟨_,r,h⟩ => polar_orthogonal bare ret ff off ex (.inl am_refl) r h)
  obtain ⟨p,fxp⟩ := affine_total bare live hit total zero f x
  have first := polar_first bare ret total zero ee
  have pf := first f f x p e o e fxp (fun _ _ => Iff.rfl)
    ((pencil_level_one bare ret ee f f).mp ff) xf
  have px := first x f x p o n n fxp
    (affine_interchange bare live hit total (a:=o) (b:=n) (c:=o) (d:=n)
      (fun _ _ => Iff.rfl)) fx xx
  have pp := polar_second bare ret total zero ee p f x p e n o fxp neg pf px
  obtain ⟨z,norm,nz⟩ := polar_norm bare ret total ee p
  have zo := pencil_value_unique bare ret ee p p z o norm pp
  have blank := nz.mp (fun i zi => zero i ((zo i).mp zi))
  exact blank f (sym _ _ ((pencil_level_one bare ret ee p f).mpr pf))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPolarAction
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

omit ret in
theorem polar_column (r : SameViews Q R)
    (xu : ∀ t, S x t ↔ Q u t) (y : X) :
    ReadThrough Q R (fun a b => S b a) y x ↔ R y u := by
  have sym := bare_symmetric bare
  exact views_through_column r (fun a => (Iff.intro (sym a u) (sym u a)).trans (xu a).symm)


/-- Scaling the first argument scales the reading by the same action.
    Scaling the other argument uses the transpose. -/
theorem polar_actions {e : X} (t : SameViews Q T) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    (∀ x y z u a, value x y z → (∀ i, T x i ↔ Q u i) →
      (∀ i, T z i ↔ Q a i) → value u y a) ∧
    (∀ x y z v b, value x y z → (∀ i, T y i ↔ Q v i) →
      (∀ i, T i z ↔ Q b i) → value x v b) := by
  intro value
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have adj := polar_adj bare t
  constructor
  · intro x y z u a h xu za
    refine ⟨((views_paired sym t).1.2.2 za e).mp h.1,?_⟩
    intro R r
    exact (polar_column (S:=T) bare r xu y).symm.trans
      ((h.2 _ (views_product sym r adj)).trans (polar_column (S:=T) bare r za e))
  intro x y z v b h yv zb
  refine ⟨((views_paired sym adj).1.2.2 zb e).mp h.1,?_⟩
  intro R r
  exact (views_through r yv).symm.trans
    ((h.2 _ (views_product sym t r)).trans
      ((overlap_commute live bare t r e z).trans (polar_column (S:=fun a b => T b a) bare r zb e)))


omit ret in
theorem polar_commuting (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (r : SameViews Q R) (s : SameViews Q S)
    (ex : ∀ i, R e i ↔ Q x i) (ea : ∀ i, S e i ↔ Q a i)
    (xu : ∀ i, S x i ↔ Q u i) : ∀ i, R a i ↔ Q u i :=
  fun i => (views_through r ea).symm.trans
    ((overlap_commute live bare s r e i).trans ((views_through s ex).trans (xu i)))

variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

/-- A square root of the opposite action cannot agree with its
    transpose even at the reference. Otherwise the image of the
    reference would cancel the squared norm of a perpendicular unit. -/
theorem polar_distinct (zero : Origin Q o) (ee : Q e e) :
    ∃ T, SameViews Q T ∧ ∃ m n, (∀ i, T e i ↔ Q m i) ∧ (∀ i, T i e ↔ Q n i) ∧
      ¬ Contact.Row Q m n := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  obtain ⟨f,ff,off,_⟩ := overlap_perpendicular bare live ee
  obtain ⟨a,neg,nz,_⟩ := projection_opposite bare zero ee
  have ea := polar_axis_link bare live total ee (projection_flip neg)
    (.inl am_refl) (polar_zero_axis zero e) (polar_zero_axis zero e)
  obtain ⟨R,r,ea',_⟩ := pencil_transport bare ret ee ea ((total a).resolve_left nz)
  obtain ⟨T,t,sq⟩ := pencil_square bare ret ee r
  have p := views_paired sym t
  obtain ⟨m,em⟩ := p.1.1 e
  obtain ⟨n,en⟩ := (views_paired sym (polar_adj bare t)).1.1 e
  refine ⟨T,t,m,n,em,en,?_⟩
  intro mn
  have ma : ∀ i, T m i ↔ Q a i :=
    fun i => (views_through t em).symm.trans ((sq e i).symm.trans (ea' i))
  have act := polar_actions (e:=e) bare ret t
  have v := act.2 e e e m m ((pencil_level_one bare ret ee e e).mp ee) em
    (fun i => (en i).trans (mn i).symm)
  exact polar_nonnull bare ret total zero ee ff off ((p.1.2.2 em e).mp (.inl am_refl)) neg
    (act.1 e m m m a v em ma)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPolarDifference
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret
variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

omit ret in
/-- Any admissible action preserves every link, including a blank
    second argument. Arbitrary output names may be used. -/
theorem polar_motion (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (hit : ∃ i j, Q i j) (p : Contact.Paired Q H G)
    (ax : H a x) (by' : H b y) (cu : H c u) (dv : H d v)
    (l : ActiveLink Q a b c d) : ActiveLink Q x y u v :=
  affine_motion_images p cu dv l (fun _ _ ai bj =>
    affine_exact bare live hit total (affine_rename bare live hit
      (affine_motion_row p ax ai) (affine_motion_row p by' bj)))


omit ret total in
theorem polar_fixed_zero (zero : Origin Q o) (r : SameViews Q R) :
    ∀ i, R o i ↔ Q o i :=
  fun i => ⟨fun h => (polar_quiet bare zero r h).elim,fun h => (zero i h).elim⟩


/-- Subtract the two actions at the unit. Transport this one
    difference to every scalar by commutation with its action. -/
theorem polar_delta (zero : Origin Q o) (ee : Q e e) (t : SameViews Q T)
    (em : ∀ i, T e i ↔ Q m i) (en : ∀ i, T i e ↔ Q n i)
    (diff : ¬ Contact.Row Q m n) :
    ∃ D, SameViews Q D ∧ ∀ z u v w, Contact.A Q e z →
      (∀ i, T z i ↔ Q u i) → (∀ i, T i z ↔ Q v i) → (∀ i, D z i ↔ Q w i) →
      ActiveLink Q u v w o := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have hit : ∃ i j, Q i j := ⟨e,e,ee⟩
  have adj := polar_adj bare t
  obtain ⟨d,mn⟩ := affine_difference bare live hit total zero m n
  have ed := polar_axis_link bare live total ee (projection_flip mn)
    (((views_paired sym adj).1.2.2 en e).mp (.inl am_refl))
    (((views_paired sym t).1.2.2 em e).mp (.inl am_refl)) (polar_zero_axis zero e)
  obtain ⟨D,s,sd,_⟩ := pencil_transport bare ret ee ed
    ((total d).resolve_left (fun h => diff ((projection_zero bare zero mn).mp h)))
  refine ⟨D,s,?_⟩
  intro z u v w ez zu zv zw
  rcases total z with blank|present
  · have row {S : X → X → Prop} {a : X} (r : SameViews Q S) (za : ∀ i, S z i ↔ Q a i) :
        Contact.Row Q a o :=
      fun i => ⟨fun h => (polar_quiet bare blank r ((za i).mpr h)).elim,
        fun h => (zero i h).elim⟩
    exact affine_exact bare live hit total (affine_diagonals bare live hit
      (am_trans (row t zu) (am_rev (row adj zv))) (row s zw))
  obtain ⟨R,r,rz,_⟩ := pencil_transport bare ret ee ez present
  exact polar_motion bare total live hit (views_paired sym r)
    (polar_commuting bare live r t rz em zu)
    (polar_commuting bare live r adj rz en zv)
    (polar_commuting bare live r s rz sd zw) (polar_fixed_zero bare zero r) mn


/-- Polarization. Taking the difference of two cross terms
    cancels the reversed mixed entry. The remaining coefficient is
    invertible since the two actions differ on the unit. -/
theorem polar_compute (zero : Origin Q o) (ee : Q e e) (x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∃ z, value x y z := by
  intro value
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have hit : ∃ i j, Q i j := ⟨e,e,ee⟩
  have swap {i j k l : X} (h : ActiveLink Q i j k l) :=
    affine_interchange bare live hit total h
  obtain ⟨T,t,m,n,em,en,diff⟩ := polar_distinct bare ret total zero ee
  obtain ⟨D,s,delta⟩ := polar_delta bare ret total zero ee t em en diff
  have p := views_paired sym t
  have q := views_paired sym s
  obtain ⟨a,ya⟩ := p.1.1 y
  obtain ⟨h,eh,cross⟩ := polar_cross bare ret total zero ee x y
  obtain ⟨j,ej,other⟩ := polar_cross bare ret total zero ee x a
  obtain ⟨b,hb⟩ := p.1.1 h
  obtain ⟨c,bc⟩ := affine_difference bare live hit total zero b j
  obtain ⟨z,zc⟩ := q.1.2.1 c
  have ec := polar_axis_link bare live total ee (projection_flip bc)
    ej ((p.1.2.2 hb e).mp eh) (polar_zero_axis zero e)
  refine ⟨z,(q.1.2.2 zc e).mpr ec,polar_match bare total ret hit ?_⟩
  intro no
  apply polar_possible bare ret ee x y
  rintro ⟨i,xi⟩
  apply polar_possible bare ret ee y x
  rintro ⟨w,yw⟩
  obtain ⟨u,iu⟩ := p.1.1 i
  obtain ⟨v,iv⟩ := (views_paired sym (polar_adj bare t)).1.1 i
  obtain ⟨g,wg⟩ := p.1.1 w
  obtain ⟨l,il⟩ := q.1.1 i
  have act := polar_actions (e:=e) bare ret t
  have vj := other v g (act.2 x y i a v xi ya iv) (act.1 y x w a g yw ya wg)
  have ub := polar_motion bare total live hit p (polar_fixed_zero bare zero t)
    iu wg hb (cross i w xi yw)
  have bj := swap (active_join (active_rev (swap ub)) (swap vj))
  have lc := projection_unique bare (active_join (active_rev bj) (delta i u v l xi.1 iu iv il)) bc
  have iz : Contact.Row Q i z := by
    intro r
    obtain ⟨k,rk⟩ := q.2.1.1 r
    exact (q.2.2 il rk).trans ((lc k).trans (q.2.2 zc rk).symm)
  exact no (fun R r => (xi.2 R r).trans ((polar_read bare ret ee i z).mpr (fun t _ => iz t) R r))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPolarReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}

/-- The only decision here is whether an individual row is inhabited.
    In particular no comparison between two units is an argument. -/
theorem polar_values (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a))
    (rows : ∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) :
    ∀ e, Q e e →
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    (∀ x y, ∃ z, value x y z ∧ ∀ w, value x y w → Contact.Row Q z w) ∧
    (∀ x, ∃ z, value x x z ∧ (Origin Q z ↔ Origin Q x)) ∧
    (∀ x, ∃ z, Contact.A Q e z ∧ Contact.Agree Q e x z) ∧
    (∀ x y, (∃ R, SameViews Q R ∧ R y x) ∨ ¬ ∃ R, SameViews Q R ∧ R y x) := by
  obtain ⟨_,bare,ret⟩ := entries
  have total : ∀ x, Origin Q x ∨ ∃ t, Q x t := fun x =>
    (rows x).elim Or.inr (fun no => .inl (fun i h => no ⟨i,h⟩))
  intro e ee value
  obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
  have get := polar_compute bare ret total zero ee
  refine ⟨?_,polar_norm bare ret total ee,?_,?_⟩
  · intro x y
    obtain ⟨z,v⟩ := get x y
    exact ⟨z,v,fun w => pencil_value_unique bare ret ee x y z w v⟩
  · intro x
    obtain ⟨z,v⟩ := get x e
    exact ⟨z,(affine_value bare ret ee x z).mp v⟩
  intro x y
  obtain ⟨z,v⟩ := get x y
  exact (pencil_value_iff bare ret ee x y).mpr ⟨z,v,total z⟩


/-- The forward implication uses polarization before invoking the
    previously established return criterion. -/
theorem polar_forward (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a))
    (rows : ∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a := by
  obtain ⟨e,_,ee,_⟩ := bare_unit entries.2.1 entries.1
  exact stable_full_iff.mpr ⟨entries,e,ee,fun k _ =>
    (polar_values entries rows e ee).2.2.2 e k⟩


theorem polar_reverse (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    (∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) := by
  obtain ⟨entries,all⟩ := stable_full_read given
  have total := (affine_all_units entries).mp (fun _ ee =>
    ((affine_axis entries.2.1 entries.2.2 ee).mpr (all _ ee)).1)
  exact ⟨entries,fun x => (total x).elim
    (fun h => .inr (fun ⟨i,xi⟩ => h i xi)) Or.inl⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPolarLocal
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}

/-- Test the second equality on the square of each unit axis.
    Both x and a lie on that same axis. In the empty case, testing
    just those columns suffices to prove the entire row blank. -/
theorem polar_local (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    (∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) := by
  obtain ⟨hit,bare,read⟩ := given
  have sym := bare_symmetric bare
  have axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
    intro e x ee ex
    obtain ⟨T,t|zero,test⟩ := read e x ee ex
    · refine .inr ⟨T,t,?_⟩
      intro S s
      obtain ⟨a,ea,hit⟩ := overlap_hit sym ee (views_product sym t (views_product sym s t))
      exact ⟨a,(test S s a ea).mpr hit,hit⟩
    left
    have quiet : ∀ b, Contact.A Q e b → ¬ Q x b := by
      intro b eb xb
      obtain ⟨_,_,j,_,jb⟩ := (test Q (views_self Q) b eb).mp xb
      exact zero j b jb
    intro a xa
    obtain ⟨E,f,i,EE,Ee,fi,off⟩ := bare_cover bare ee
    obtain ⟨U,u|blank,all⟩ := read E e EE Ee
    · have v := views_product sym u (views_product sym (views_self Q) u)
      have hit := overlap_hit sym EE v
      obtain ⟨b,Eb,bhit⟩ := hit
      obtain ⟨_,_,p,move⟩ := overlap_move sym Ee u ⟨b,(all Q (views_self Q) b Eb).mpr bhit,bhit⟩
      have Ex := local_incidence ((p.1.2.2 move x).mpr (local_incidence ex))
      exact bare_active bare EE fi off (k:=e) (fun h => h e Ee ee) Ex xa quiet
    obtain ⟨_,_,j,_,je⟩ := (all Q (views_self Q) e Ee).mp ee
    exact blank j e je

  have live := overlap_populated axis
  have total := (affine_status bare live hit).mp (fun _ _ ee ex => overlap_axis_decide axis ee ex)
  exact ⟨⟨hit,bare,overlap_entry bare live⟩,fun x =>
    (total x).elim (fun h => .inr (fun ⟨i,xi⟩ => h i xi)) Or.inl⟩


/-- In the reverse implication, first establish the entire reading
    for each live axis row, then restrict to columns on its axis. -/
theorem polar_extend (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a))
    (rows : ∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) := by
  obtain ⟨hit,bare,ret⟩ := entries
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  refine ⟨hit,bare,?_⟩
  intro e x ee ex
  rcases rows x with ⟨i,xi⟩|blank
  · obtain ⟨T,t,all⟩ := live e x i ee ex xi
    exact ⟨T,.inl t,fun _ s a _ => overlap_full sym ex t all s a⟩
  refine ⟨fun _ _ => False,.inr (fun _ _ h => h),?_⟩
  intro S s a _
  exact ⟨fun h => (polar_quiet bare (fun i xi => blank ⟨i,xi⟩) s h).elim,
    fun ⟨_,_,_,_,h⟩ => h.elim⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPolarSelection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}

/-- Repopulate the exact axis test from an arbitrary selected solution. -/
theorem polar_recover {K L : X → X → X → Prop} (s : rax_solution Q e K L) (ee : Q e e) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) := by
  obtain ⟨entries,rows⟩ := polar_reverse (pencil_recover s ee)
  exact polar_extend entries rows


/-- Both faces, uniqueness, duality, the exponent, and the original
    axis condition with the rule recording it in the solution. -/
theorem polar_select (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, value x y z ∧ S z e a
    let B (x y b : X) := ∃ z t o, value x y z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    ((∀ x y z, hs_dual C x y z ↔ B x y z) ∧ (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ∧
    (∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) ∧
    (∀ e, Q e e →
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    (∀ x y, ∃ z, value x y z ∧ ∀ w, value x y w → Contact.Row Q z w) ∧
    (∀ x, ∃ z, value x x z ∧ (Origin Q z ↔ Origin Q x)) ∧
    (∀ x, ∃ z, Contact.A Q e z ∧ Contact.Agree Q e x z) ∧
    (∀ x y, (∃ R, SameViews Q R ∧ R y x) ∨ ¬ ∃ R, SameViews Q R ∧ R y x)) ∧
    ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨entries,rows⟩ := polar_local given
  obtain ⟨mark,all⟩ := pencil_select (polar_forward entries rows)
  refine ⟨mark,?_⟩
  intro e ee add mul value S C B
  obtain ⟨sol,unique,obs,dual,back,powers,_⟩ := all e ee
  have localTest := polar_recover sol ee
  obtain ⟨again,support⟩ := polar_local localTest
  exact ⟨sol,unique,obs,dual,back,powers,(hs_member_rule sol _).mp
    ⟨localTest,support,polar_values again support,hs_member_rule sol⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.polar_select
