import RHAxisReadBoundary

set_option autoImplicit false
set_option genInjectivity false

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

theorem opposed_equivalent :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) ↔
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :=
  ⟨opposed_forward,opposed_all⟩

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

/-- Include the empty table. Every contact must come from an actual
    solution, and conversely the solutions report exactly the contacts. -/
theorem opposed_contacts :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) ↔
    ∀ k t, Q k t ↔ ∃ e, Q e e ∧
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧ Links (PathPartner Q e) k t :=
  opposed_equivalent.trans axisread_contacts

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

/-- Read either graph alone, recovering the table, both graphs
    and the uniform equation without the original input proof. -/
theorem opposed_restore (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ F : X → X → X → Prop, F = K ∨ F = L →
    let T := ContactLevel (Links F)
    Equivalent Q T ∧
    (∀ i, (∃ r, ∀ y, F r y i) ↔ Contact.Row Q e i) ∧
    (∀ x y z, K x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathCompact T i x y z) ∧
    (∀ x y z, L x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathPartner T i x y z) ∧
    (∀ x k t, T k t ↔ ∃ o d z, Origin T o ∧
      PairLink T x k d o ∧ PairLink T d o x z ∧ T t z ∧
      (Contact.Agree T z x o ∨ ∃ H G, Contact.Paired T H G ∧
        ∀ A B, Contact.Paired T A B → ∀ i j u v, A z i → B x j → H i u → G v j → T u v)) := by
  intro F side T
  obtain ⟨levels,unit,left,right,old⟩ := axisread_restore s ee F side
  exact ⟨levels,unit,left,right,opposed_all old⟩

/-- Existence of a nonempty example with the same criterion. -/
theorem opposed_exists :
    ∃ (X : Type) (Q : X → X → Prop),
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) ∧
    (∀ k t, Q k t ↔ ∃ e, Q e e ∧
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧ Links (PathPartner Q e) k t) := by
  obtain ⟨X,Q,⟨live,old⟩,contacts,_⟩ := axisread_exists
  exact ⟨X,Q,live,opposed_all old,contacts⟩

/-- A single active cell determines the resulting action on every
    row. Here H and A can be any two changes hitting that cell. -/
theorem opposed_action (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v))
    (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (za : H z a) (zb : A z b) (ax : Q a x) (bx : Q b x)
    (yu : H y u) (yv : A y v) : Contact.Row Q u v := by
  have joint := unitrow_joint.mp (axisread_extract (opposed_forward h))
  obtain ⟨t,tx⟩ := p.2.1.2.1 x
  have zt := (p.2.2 za tx).mpr ax
  obtain ⟨e,_,_,ee,ez,_⟩ := unitrow_cover joint.2 zt
  obtain ⟨_,_,r,ez'⟩ := unitrow_reach joint.1 ee zt ez
  obtain ⟨w,wy⟩ := r.1.2.1 y
  have ab := (q.1.2.2 zb a).mp (local_incidence ((p.1.2.2 za z).mp (.inl am_refl)))
  have row := ge_touch (frame_direction.mp ab) ax bx
  have rp := repeat_paired.mpr (sc_join (repeat_paired.mp r) (repeat_paired.mp p))
  have rq := repeat_paired.mpr (sc_join (repeat_paired.mp r) (repeat_paired.mp q))
  exact reread_pin (x:=w) (u:=u) (v:=v) (a:=a) (b:=b) (unitrow_total joint ee)
    rp rq ⟨z,ez',za⟩ ⟨z,ez',zb⟩ row ⟨y,wy,yu⟩ ⟨y,wy,yv⟩

/-- Once return has been proved, one successful crossing already
    works at every paired image. This is a conclusion about a given
    change and cannot be assumed while proving the forward theorem. -/
theorem opposed_one (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v))
    (p : Contact.Paired Q H G) :
    (∃ u v, H z u ∧ G v x ∧ Q u v) ↔
    ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v := by
  constructor
  · rintro ⟨a,b,za,bx,ab⟩ A B q i j u v zi xj iu vj
    obtain ⟨c,ac⟩ := p.1.1 a
    obtain ⟨d,ud⟩ := p.1.1 u
    have cx := (p.2.2 ac bx).mp ab
    have joint := unitrow_joint.mp (axisread_extract (opposed_forward h))
    obtain ⟨_,_,_,ee,_⟩ := unitrow_cover joint.2 cx
    have same := reread_invariant.mp (unitrow_order joint ee) A B q z x i j zi xj
    have sq := repeat_paired.mpr (sc_join (repeat_paired.mp p) (repeat_paired.mp p))
    exact (p.2.2 ud vj).mpr ((same _ _ sq c d ⟨a,za,ac⟩ ⟨u,iu,ud⟩).mp cx)
  intro all
  obtain ⟨u,zu⟩ := p.1.1 z
  obtain ⟨v,vx⟩ := p.2.1.2.1 x
  exact ⟨u,v,zu,vx,all Eq Eq (repeat_paired.mpr (sc_refl Q)) z x u v rfl rfl zu vx⟩

/-- No choice of root affects the two-step result anywhere on the table. -/
theorem opposed_unique (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v))
    (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (first : ∃ u v, H z u ∧ G v x ∧ Q u v)
    (second : ∃ u v, A z u ∧ B v x ∧ Q u v)
    (yi : H y i) (iu : H i u) (yj : A y j) (jv : A j v) : Contact.Row Q u v := by
  obtain ⟨r,s,zr,sx,rs⟩ := first
  obtain ⟨a,b,za,bx,ab⟩ := second
  obtain ⟨c,rc⟩ := p.1.1 r
  obtain ⟨d,ad⟩ := q.1.1 a
  have pp := repeat_paired.mpr (sc_join (repeat_paired.mp p) (repeat_paired.mp p))
  have qq := repeat_paired.mpr (sc_join (repeat_paired.mp q) (repeat_paired.mp q))
  exact opposed_action (z:=z) (y:=y) h pp qq ⟨r,zr,rc⟩ ⟨a,za,ad⟩
    ((p.2.2 rc sx).mp rs) ((q.2.2 ad bx).mp ab) ⟨i,yi,iu⟩ ⟨j,yj,jv⟩

#print axioms opposed_twice
#print axioms opposed_split
#print axioms opposed_uniform
#print axioms opposed_pin
#print axioms opposed_exchange
#print axioms opposed_preserve
#print axioms opposed_blank
#print axioms opposed_own
#print axioms opposed_column
#print axioms opposed_pair
#print axioms opposed_forward
#print axioms opposed_backward
#print axioms opposed_all
#print axioms opposed_equivalent
#print axioms opposed_inputs
#print axioms opposed_contacts
#print axioms opposed_select
#print axioms opposed_restore
#print axioms opposed_exists
#print axioms opposed_action
#print axioms opposed_one
#print axioms opposed_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
