import DirectionalTests

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## RHEarlyPairMove -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i j k l p q r t u v x y z : X}
variable {L : X → X → X → Prop} {h : X}
variable {H G A B R N : X → X → Prop}

/-- Moving the first slot by H moves its reading by the inverse
    partner. Use commutativity to pass H through each test. -/
theorem early_pair_first (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (comm : hs_pair_order Q)
    (h : sc_pair Q H G) (xu : H x u) (ba : G b a) (r : RawRead Q e x y a) :
    RawRead Q e u y b := by
  have eb := (h.2.1.2.2 ba e).mpr (frame_direction.mp r.1)
  apply raw_of_match sym loop run (frame_direction.mpr eb)
  intro A B p i j ui ej
  obtain ⟨k,ek⟩ := h.1.1 e
  obtain ⟨v,kv⟩ := p.1.1 k
  obtain ⟨l,jl⟩ := h.1.1 j
  have q := repeat_paired.mp p
  have vl := comm h q ek kv ej jl
  have read := r.2.1 _ _ (repeat_paired.mpr (sc_join h q)) i v ⟨u,xu,ui⟩ ⟨k,ek,kv⟩
  exact read.trans ((vl a).trans (h.2.2 jl ba).symm)

/-- Turning both arguments transposes the cell. The same test
    moves across the perpendicular motion by pencil balance. -/
theorem early_pair_turn (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (xu : R x u) (yv : R y v) : Contact.Match Q u v y x := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ L J, pmv_pair Q L J ∧ L e a :=
    fun h => hs_closure_axes zero sym (repeat_closure sym loop run) h
  intro H G p i j ui yj
  obtain ⟨l,jl⟩ := rot.1.left j
  have test := hs_pencil_balance sym rot fe zero slide oe axes off (repeat_paired.mp p) ui yj yv jl
  exact test.trans ((rot.1.edge xu jl).symm.trans ⟨sym _ _,sym _ _⟩)

/-- A point can be moved to a contact of e by a paired change,
    or it misses the entire reference direction. -/
theorem early_pair_split (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (x : X) :
    Same Q e x o ∨ ∃ H G u, sc_pair Q H G ∧ H x u ∧ Q u e := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  rcases hs_axis_split sym rot fe zero
    (hs_closure_axes zero sym (repeat_closure sym loop run)) off cover x with ⟨k,ek,xk⟩|quiet
  · obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align ek)).resolve_left
      (fun z => z x (sym _ _ xk))
    obtain ⟨u,ux⟩ := p.2.1.2.1 x
    exact .inr ⟨_,_,u,rb_shift_back (sc_swap sym p),ux,((sc_swap sym p).2.2 ux h).mpr xk⟩
  exact .inl (fun t et => ⟨fun q => (quiet t et q).elim,fun q => (zero t q).elim⟩)

end

/-! ## RHReadingAxis -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q H G : X → X → Prop} {e a b c x y u v : X}

/-- Testing the transposed cells amounts to testing their originals
    with the inverse partner. -/
theorem raw_transpose (sym : ∀ x y, Q x y → Q y x) (m : Contact.Match Q x y u v) :
    Contact.Match Q y x v u := by
  intro A B p i j yi vj
  obtain ⟨s,sx⟩ := p.2.1.2.1 x
  obtain ⟨t,tu⟩ := p.2.1.2.1 u
  have inv := repeat_paired.mpr (rb_shift_back (sc_swap sym (repeat_paired.mp p)))
  have test := m _ _ inv s t sx tu
  have row : Q y s ↔ Q v t :=
    ⟨fun h => sym _ _ (test.mp (sym _ _ h)),fun h => sym _ _ (test.mpr (sym _ _ h))⟩
  exact (p.2.2 yi sx).symm.trans (row.trans (p.2.2 vj tu))

/-- Pull both second arguments back through the same partner.
    The first arguments remain available for every paired test. -/
theorem raw_second (m : Contact.Match Q x y u v) (p : sc_pair Q H G)
    (by' : G b y) (cv : G c v) : Contact.Match Q x b u c := by
  intro A B r i j xi uj
  obtain ⟨s,is'⟩ := p.1.1 i
  obtain ⟨t,jt⟩ := p.1.1 j
  have q := repeat_paired.mpr (sc_join (repeat_paired.mp r) p)
  have test := m _ _ q s t ⟨i,xi,is'⟩ ⟨j,uj,jt⟩
  exact (p.2.2 is' by').trans (test.trans (p.2.2 jt cv).symm)

/-- The opposite readings determine one another at the reference.
    Transposing the final comparison gives a reading of (a,e). -/
theorem raw_axis_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ea : Contact.A Q e a) :
    Origin Q a ∨ ∃ z, Contact.A Q e z ∧ Contact.Match Q a e e z := by
  rcases run a ea with zero|⟨x,y,u,v,eu,ev,xy,yx,read,hit⟩
  · exact .inl zero
  obtain ⟨H,G,p,_,ve⟩ := repeat_legs sym loop eu ev xy yx hit
  obtain ⟨z,zv⟩ := p.2.1.2.1 v
  have ez := frame_direction.mpr ((p.2.1.2.2 zv e).mpr (frame_direction.mp ev))
  have ue := raw_chain (raw_transpose sym (raw_flip xy)) yx
  exact .inr ⟨z,ez,raw_chain (raw_transpose sym read) (raw_second ue p ve zv)⟩

/-- Reproduction supplies readings for every pair on the reference
    direction, even when one or both rows are blank. -/
theorem raw_axis_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ea : Contact.A Q e a) (eb : Contact.A Q e b) :
    ∃ z, RawRead Q e a b z := by
  rcases raw_axis_match sym loop run ea with zero|⟨z,ez,m⟩
  · refine ⟨a,ea,?_,.inl zero⟩
    intro A B p i j ai _
    have blank := (sc_origin (repeat_paired.mp p) ai).mp zero
    exact ⟨fun h => (blank b h).elim,fun h => (zero j (sym _ _ h)).elim⟩
  rcases contact_reach sym loop run (frame_direction.mp eb) with zero|⟨H,G,p,hb⟩
  · refine ⟨b,eb,?_,.inl zero⟩
    intro A B q i j _ _
    exact ⟨fun h => (zero i (sym _ _ h)).elim,fun h => (zero j (sym _ _ h)).elim⟩
  have q := rb_shift_back (sc_swap sym p)
  obtain ⟨c,cz⟩ := q.2.1.2.1 z
  have ec := frame_direction.mpr ((q.2.1.2.2 cz e).mpr (frame_direction.mp ez))
  exact ⟨c,raw_of_match sym loop run ec (raw_second m q hb cz)⟩

end

/-! ## RHReadingReturn -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e a b m p q u v x y : X}
variable {h : X}
variable {A T : X → X → Prop}

/-- A complete report at one cell suffices to reproduce all its
    answers, including their names, by comparing opposite outputs. -/
theorem raw_again (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (read : RawRead Q e x y a) :
    ∃ u v, Contact.Opposite (RawRead Q e) (RawRead Q e) u v ∧ RawRead Q e v u a ∧
      ∀ b, (Contact.A Q e b ∧ Contact.Match Q x y e b) ↔ RawRead Q e v u b := by
  obtain ⟨p,q,u,v,pq,qp,vu⟩ := ((raw_reproduce sym loop).mp run a).mp read.1
  have m := raw_chain read.2.1 (raw_flip vu.2.1)
  exact ⟨u,v,⟨p,q,.inl ⟨pq,qp⟩⟩,vu,fun _ =>
    ⟨fun b => raw_of_match sym loop run b.1 (raw_chain (raw_flip m) b.2),
      fun b => ⟨b.1,raw_chain m b.2.1⟩⟩⟩

/-- Compare each cell with the two outputs of a single cell in
    opposite orders. Require exactly the same reference readings
    for all names and at least one actual answer. -/
def WholeReading (Q : X → X → Prop) (e : X) :=
  let T := RawRead Q e
  ∀ x y, ∃ u v, Contact.Opposite T T u v ∧ (∃ a, T v u a) ∧
    ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ T v u a

/-- The extra content of requiring exact return on every input is
    precisely availability of a reading at every cell. -/
theorem raw_whole (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) :
    WholeReading Q e ↔ Contact.Reproduce Q e ∧ ∀ x y, ∃ a, RawRead Q e x y a := by
  constructor
  · intro all
    have run : Contact.Reproduce Q e := by
      apply (raw_reproduce sym loop).mpr
      intro a
      refine ⟨?_,fun ⟨_,_,_,_,_,_,v⟩ => v.1⟩
      intro ea
      obtain ⟨u,v,⟨p,q,pair⟩,_,eq⟩ := all e a
      obtain ⟨pq,qp⟩ := Or.elim pair (fun h => h) (fun h => h)
      exact ⟨p,q,u,v,pq,qp,(eq a).mp ⟨ea,raw_self⟩⟩
    refine ⟨run,?_⟩
    intro x y
    obtain ⟨_,_,_,⟨a,h⟩,eq⟩ := all x y
    exact ⟨a,raw_of_match sym loop run h.1 ((eq a).mpr h).2⟩
  rintro ⟨run,total⟩ x y
  obtain ⟨a,read⟩ := total x y
  obtain ⟨u,v,p,vu,eq⟩ := raw_again sym loop run read
  exact ⟨u,v,p,⟨a,vu⟩,eq⟩

end

/-! ## RHEarlyPhase -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q P : X → X → Prop}
variable {e o f a b d i j m n p q t x y z : X}
variable {g : X}
variable {H G U V R N T : X → X → Prop}

/-- The diagonal test needed for separation concerns just one
    point x. It is obtained by applying the root to f and then
    taking the slide. The point necessarily contacts e. -/
theorem early_phase_local (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) :
    ∃ d a H G i j b x, R e d ∧ R d a ∧ sc_pair Q H G ∧
      H e i ∧ H i a ∧ G j e ∧ H f b ∧ N b x ∧ Q x e ∧
      (SameRow Q i j → RawRead Q e x x o) := by
  have ne : ¬ Origin Q e := fun z => z e loop
  obtain ⟨d,ed⟩ := rot.1.left e
  obtain ⟨a,da⟩ := rot.1.left d
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  obtain ⟨z,zf⟩ := rot.1.right f
  have zn := hs_slide_preimage sym rot fe zero slide oe no zf
  have ez := (cover z).resolve_left (fun ⟨t,ft,zt⟩ =>
    zero t ((slide.along no t ft).mp ((zn t).mp zt)))
  have nz : ¬ Origin Q z := fun q => ne ((rot.1.origin fe).mp ((rot.1.origin zf).mp q))
  obtain ⟨U,V,g,ez'⟩ := (contact_reach sym loop run ez).resolve_left nz
  have m := ir_pair rot.1 g
  have df : ir_push R U d f := ⟨e,z,ed,zf,ez'⟩
  have fd := (m.1.2.2 df f).mpr am_unit
  have ea := (ir_aligned rot.1 fe da).mp fd
  have na : ¬ Origin Q a := fun q => ne ((rot.1.origin ed).mpr ((rot.1.origin da).mpr q))
  obtain ⟨H,G,i,p,ei,ia⟩ := (repeat_roots sym loop run a ea).resolve_left na
  obtain ⟨j,je⟩ := p.2.1.2.1 e
  obtain ⟨b,fb⟩ := p.1.1 f
  obtain ⟨x,bx⟩ := slide.toParallel.total b
  exact ⟨d,a,H,G,i,j,b,x,ed,da,p,ei,ia,je,fb,bx,
    early_root_corner sym loop zero rot fe slide oe run cover ed da m df p ei ia je fb bx⟩

/-- Anisotropy only at contacts of the unit suffices for the
    separating pair. Placement of these contacts is unnecessary. -/
theorem early_phase (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) :
    ∃ P T i j, sc_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j := by
  obtain ⟨_,_,P,T,i,j,_,x,_,_,p,ei,_,je,_,_,xe,silent⟩ :=
    early_phase_local sym loop zero rot fe slide oe ((raw_whole sym loop).mp whole).1 cover
  exact ⟨P,T,i,j,p,ei,je,fun ij => diag x o xe (silent ij) zero⟩

end

/-! ## RHEarlyRay -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j m p q r t u x y z : X}
variable {h : X}
variable {H G R : X → X → Prop}

/-- A live diagonal can be detected by an actual paired test.
    Otherwise comparison with the blank would succeed identically. -/
theorem early_diagonal_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (whole : WholeReading Q e) (live : ¬ RawRead Q e c c o) :
    ∃ H G i, sc_pair Q H G ∧ H c i ∧ Q i c := by
  obtain ⟨_,m⟩ := ((raw_whole sym loop).mp whole).2 c c
  rcases m.2.2 with z|⟨_,_,i,p,h,q⟩
  · apply False.elim
    apply live
    refine ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),?_,.inl zero⟩
    intro H G r a b ca eb
    exact ⟨fun ab => (z b (sym _ _ ((m.2.1 H G r a b ca eb).mp ab))).elim,
      fun bo => (zero b (sym _ _ bo)).elim⟩
  exact ⟨_,_,i,repeat_paired.mp p,h,q⟩

/-- Every c-reading can be represented by a point silent along its
    perpendicular. Only the diagonal at c is tested. -/
theorem early_perp_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ce : Q c e) (cd : R c d) (live : ¬ RawRead Q e c c o) (x : X) :
    ∃ z, Same Q c x z ∧ Same Q d o z := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  obtain ⟨_,m⟩ := total c x
  rcases m.2.2 with blank|⟨_,_,t,p,ct,tx⟩
  · refine ⟨o,?_,fun _ _ => Iff.rfl⟩
    intro t along
    refine ⟨?_,fun h => (zero t h).elim⟩
    intro h
    obtain ⟨_,_,q,kt⟩ := early_line_motion sym loop zero rot fe run cover ce (rw_align along)
      (fun z => z x (sym _ _ h))
    obtain ⟨j,ej⟩ := q.1.1 e
    exact (blank j (sym _ _ ((m.2.1 _ _ (repeat_paired.mpr q) t j kt ej).mp (sym _ _ h)))).elim
  obtain ⟨_,_,i,q,ci,ic⟩ := early_diagonal_hit sym loop zero whole live
  have pair := repeat_paired.mp p
  have change := sc_join (rb_shift_back q) pair
  obtain ⟨z,cz⟩ := change.2.1.1 c
  have tz := (change.2.2 ⟨c,ci,ct⟩ cz).mp ic
  have read := rsl_read sym (rb_shift_back pair) ct (rb_shift_meet sym (sym _ _ tx) (sym _ _ tz))
  have miss : sx_quiet Q d z := oc_quiet sym (sc_swap sym change) cz
    (fun u du => hs_perp_line rot cd (rw_align du))
  exact ⟨z,read,fun u du =>
    ⟨fun h => (zero u h).elim,fun h => (miss u du h).elim⟩⟩

end

/-! ## RHReadingSmall -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R : X → X → Prop}
variable {e f t x y z : X}

/-- If the two contacts at the marks already determine every row,
    a point missing both marks and the predecessor of the corner is blank.
    The proof only excludes possible contacts. It never decides a bit. -/
theorem reading_small (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (xy : R x y) (ye : Q y e) (yf : Q y f)
    (bits : ∀ a b, (Q a e ↔ Q b e) → (Q a f ↔ Q b f) → SameRow Q a b)
    (ze : ¬ Q z e) (zf : ¬ Q z f) (zx : ¬ Q z x) : Origin Q z := by
  have pos {P S : Prop} (p : P) (s : S) : P ↔ S := ⟨fun _ => s,fun _ => p⟩
  have neg {P S : Prop} (p : ¬ P) (s : ¬ S) : P ↔ S :=
    ⟨fun h => (p h).elim,fun h => (s h).elim⟩
  have ff := (rot.1.edge fe fe).mpr loop
  have off := rot.2 f e fe f am_unit
  obtain ⟨v,zv⟩ := rot.1.left z
  have ve : ¬ Q v e := fun h => zf ((rot.1.edge zv fe).mpr h)
  have vf : ¬ Q v f := by
    intro h
    have same := bits v f (neg ve off) (pos h ff)
    exact zx ((rot.1.edge zv xy).mpr ((same y).mpr (sym _ _ yf)))
  have zz := rot.2 z v zv z am_unit
  have nz : ¬ Q z z := fun h =>
    zz ((rw_column sym (bits z v (neg ze ve) (neg zf vf))).mp h)
  -- A contact of z cannot be e, f or z. It must therefore agree with y
  -- whenever excluding that agreement suffices for a contradiction.
  have touch (u : X) (zu : Q z u) (no : SameRow Q u y → False) : False := by
    have ue : ¬ Q u e := by
      intro h
      have uf : ¬ Q u f := fun k => no (bits u y (pos h ye) (pos k yf))
      exact ze ((rw_column sym (bits u e (pos h loop) (neg uf (fun k => off (sym _ _ k))))).mp zu)
    have uf : ¬ Q u f := fun k =>
      zf ((rw_column sym (bits u f (neg ue off) (pos k ff))).mp zu)
    exact nz ((rw_column sym (bits u z (neg ue ze) (neg uf zf))).mp zu)
  have along : Aligned Q z x := by
    apply rw_align
    right
    rintro ⟨u,zu,xu⟩
    exact touch u zu (fun uy => rot.2 x y xy x am_unit ((rw_column sym uy).mp xu))
  intro u zu
  exact touch u zu (fun uy => rot.2 x y xy z along ((rw_column sym uy).mp zu))

/-- A live point missed by both directions would be fixed by every
    paired change. Such a point forces each directional reading to
    reduce to the single contact at its mark. -/
theorem reading_bits (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ez : sx_quiet Q e z) (fz : sx_quiet Q f z) (zt : Q z t) :
    ∀ a b, (Q a e ↔ Q b e) → (Q a f ↔ Q b f) → SameRow Q a b := by
  have outside : ¬ Aligned Q e z := by
    intro along
    obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run along).resolve_left (fun b => b t zt)
    obtain ⟨v,ev⟩ := p.2.1.1 e
    obtain ⟨u,eu,zu⟩ := rw_hit sym (rw_line.mpr ((p.2.1.2.2 ev e).mp am_unit))
      ((p.2.2 h ev).mp loop)
    exact ez u eu zu
  have axis (u : X) (eu : Aligned Q e u) : Origin Q u ∨ SameRow Q e u := by
    rcases contact_reach sym loop run eu with blank|⟨_,_,p,h⟩
    · exact .inl blank
    obtain ⟨v,zv⟩ := p.1.1 z
    have ev := oc_quiet sym p zv ez
    have same := contact_both sym both ((frame_directional sym).mpr
      (fun i ei => ⟨fun k => (ez i ei k).elim,fun k => (ev i ei k).elim⟩))
      fz (oc_quiet sym p zv fz)
    rcases pmv_spread sym (pmv_of p) h with fixed|apart
    · exact .inr fixed
    exact (outside (total_aligned_flip (rw_align (apart z v zv same)))).elim
  intro a b ae af
  refine both a b ?_ ?_
  · intro u eu
    rcases axis u (frame_direction.mp eu) with blank|same
    · exact ⟨fun h => (blank a (sym _ _ h)).elim,fun h => (blank b (sym _ _ h)).elim⟩
    exact (rw_column sym same).symm.trans (ae.trans (rw_column sym same))
  intro u fu
  obtain ⟨v,uv⟩ := rot.1.left u
  rcases axis v ((ir_aligned rot.1 fe uv).mp (frame_direction.mp fu)) with blank|same
  · have zero := (rot.1.origin uv).mpr blank
    exact ⟨fun h => (zero a (sym _ _ h)).elim,fun h => (zero b (sym _ _ h)).elim⟩
  have row : SameRow Q f u := by
    intro i
    obtain ⟨j,ij⟩ := rot.1.left i
    exact (rot.1.edge fe ij).trans ((same j).trans (rot.1.edge uv ij).symm)
  exact (rw_column sym row).symm.trans (af.trans (rw_column sym row))

end

/-! ## RHReadingBlank -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R M : X → X → Prop}
variable {e f t x y z : X}

/-- One contact in the marked direction supplies the entire reading.
    Carry the mark with the other member of the reproducing pair. -/
theorem reading_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (et : Contact.A Q e t) (xt : Q x t) :
    ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a := by
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun blank => blank x (sym _ _ xt))
  obtain ⟨a,ea⟩ := p.2.1.1 e
  have at' := sym _ _ ((p.2.2 h ea).mp loop)
  exact ⟨a,frame_direction.mpr ((p.2.1.2.2 ea e).mp am_unit),
    (frame_directional sym).mpr (rsl_read sym (rb_shift_back p) h (rb_shift_meet sym xt at'))⟩

/-- A point missed by the transverse direction and a second,
    distinguishable point on the same contact of f must also be
    missed by the marked direction. -/
theorem reading_silent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (xf : Q x f) (diff : ¬ SameRow Q x f) (fz : sx_quiet Q f z) (xz : sx_quiet Q x z) :
    sx_quiet Q e z := by
  intro t et zt
  obtain ⟨a,ea,za⟩ := reading_hit sym loop run (frame_direction.mpr (rw_align et)) zt
  have fa : sx_quiet Q f a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with zero|⟨_,_,p,h⟩
    · exact fun u _ => zero u
    exact oc_quiet sym p h (fun u fu eu =>
      rot.2 f e fe u (total_aligned_flip (rw_align fu)) (sym _ _ eu))
  have along := am_along (frame_direction.mp ea) (am_rev (contact_both sym both za fz fa))
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run along).resolve_left (fun blank => blank t zt)
  have xe := oc_quiet sym (rb_shift_back p) h xz
  apply diff
  refine both x f ?_ ((frame_directional sym).mpr (rb_shift_meet sym xf ((rot.1.edge fe fe).mpr loop)))
  intro u eu
  have xu : sx_quiet Q x u := by
    rcases contact_reach sym loop run (frame_direction.mp eu) with zero|⟨_,_,q,k⟩
    · exact fun i _ => zero i
    exact oc_quiet sym q k xe
  exact ⟨fun h => (xu x (.inl rfl) (sym _ _ h)).elim,
    fun h => (hs_perp_line rot fe (frame_direction.mp eu) h).elim⟩

/-- The incoming point of the transverse mark gives a blank under
    the forward change. No projection, prior blank, cover or placement
    is needed to construct it. -/
theorem reading_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e) : ∃ o, Origin Q o := by
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨z,nz⟩ := m.1 n
  obtain ⟨x,xy⟩ := rot.1.right y
  have yf := (m.2.2 fy f (.inl rfl)).mp ((rot.1.edge fe fe).mpr loop)
  have xf := (rot.1.edge xy fe).mpr ye
  have xn := (rot.1.edge xy nf).mpr yf
  have diff : ¬ SameRow Q x f := fun h => rot.2 n f nf n am_unit (sym _ _ ((h n).mp xn))
  have fz : sx_quiet Q f z := fun t ft zt =>
    hs_perp_line rot nf (rw_align ft) ((m.2.2 nz t ft).mpr zt)
  have live : ¬ Origin Q x := fun b => b f xf
  have zy := m.2.1 live nz fy (rb_shift_meet sym (sym _ _ xn) (sym _ _ xf))
  have xz : sx_quiet Q x z := fun t xt zt =>
    rot.2 x y xy t (total_aligned_flip (rw_align xt)) (sym _ _ ((zy t xt).mp zt))
  have ez := reading_silent sym loop rot fe run both xf diff fz xz
  refine ⟨z,?_⟩
  intro t zt
  have bits := reading_bits sym loop rot fe run both ez fz zt
  exact reading_small sym loop rot fe xy ye yf bits
    (ez e (.inl rfl)) (fz f (.inl rfl)) (xz x (.inl rfl)) t zt

end

/-! ## RHEarlyRigid -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b m n p q r s t u v x y z : X}
variable {R N : X → X → Prop}

/-- On the reference axis, the transverse reading is silent. A
    forward change fixing the blank fixes the transverse mark. Its
    contacts therefore distinguish any two different axial rows. -/
theorem early_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (oo : M o o)
    (ex : Aligned Q e x) (live : ¬ Origin Q x) (xy : M x y) : SameRow Q x y := by
  obtain ⟨v,fv⟩ := m.1 f
  have ne : ¬ Origin Q e := fun z => z e loop
  have fo : Same Q e f o := fun t et =>
    ⟨fun q => (hs_perp_line rot fe (rw_align et) q).elim,fun q => (zero t q).elim⟩
  have vo := m.2.1 ne fv oo fo
  have row := both f v ((frame_directional sym).mpr (fun t et =>
    (fo t et).trans (vo t et).symm)) ((frame_directional sym).mpr (m.2.2 fv))
  obtain ⟨_,_,p,px⟩ := (contact_reach sym loop run ex).resolve_left live
  have fx : sx_quiet Q f x := oc_quiet sym p px (fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))
  have ey := (cover y).resolve_left
    (fun ⟨t,ft,yt⟩ => fx t ft ((m.2.2 xy t ft).mpr yt))
  have ax := total_aligned_flip ((p.1.2.2 px y).mp (total_aligned_flip ey))
  rcases rw_line.mpr ax with same|apart
  · exact same
  have along : Aligned Q f x := by
    apply rw_align
    right
    rintro ⟨t,ft,xt⟩
    have nt : ¬ Origin Q t := fun z => z x (sym _ _ xt)
    have test := m.2.1 nt fv xy (rb_shift_meet sym ft xt)
    exact apart ⟨t,xt,(test t (.inl rfl)).mp ((row t).mp ft)⟩
  exact (rot.2 f e fe e (total_aligned_flip ((p.1.2.2 px f).mpr along)) loop).elim

/-- An axial hit supplies the one representative needed to compare
    the input to its image. Silence instead passes through the blank.
    Joint separation then fixes the entire row. -/
theorem early_rigid (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (oo : M o o) (xy : M x y) : SameRow Q x y := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have ne : ¬ Origin Q e := fun z => z e loop
  refine both x y ((frame_directional sym).mpr ?_) ((frame_directional sym).mpr (m.2.2 xy))
  rcases hs_axis_split sym rot fe zero (hs_closure_axes zero sym (repeat_closure sym loop run))
    off cover x with ⟨t,et,xt⟩|silent
  · obtain ⟨a,ea,xa⟩ := reading_hit sym loop run (frame_direction.mpr (rw_align et)) xt
    obtain ⟨b,ab⟩ := m.1 a
    have read := (frame_directional sym).mp xa
    have live : ¬ Origin Q a := fun z => z t ((read t et).mp xt)
    have row := early_axis sym loop zero rot fe run cover both m oo (frame_direction.mp ea) live ab
    have yb := m.2.1 ne xy ab read
    exact fun u eu => (read u eu).trans ((row u).trans (yb u eu).symm)
  have xo : Same Q e x o := fun t et =>
    ⟨fun q => (silent t et q).elim,fun q => (zero t q).elim⟩
  have yo := m.2.1 ne xy oo xo
  exact fun t et => (xo t et).trans (yo t et).symm

/-- If two forward changes carry the blank around a cycle, their
    composite fixes each row. No placement of the inputs is needed. -/
theorem early_cancel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (n : ContactForward Q f N)
    (oa : M o a) (ao : N a o) (xy : M x y) (yz : N y z) : SameRow Q x z := by
  refine early_rigid (M:=Chain M N) sym loop zero rot fe run cover both
    ⟨?_,?_,?_⟩ ⟨a,oa,ao⟩ ⟨y,xy,yz⟩
  · intro u
    obtain ⟨v,uv⟩ := m.1 u
    obtain ⟨w,vw⟩ := n.1 v
    exact ⟨w,v,uv,vw⟩
  · rintro _ _ _ _ _ nk ⟨_,p,q⟩ ⟨_,r,s⟩ same
    exact n.2.1 nk q s (m.2.1 nk p r same)
  rintro x y ⟨_,p,q⟩ t ft
  exact (m.2.2 p t ft).trans (n.2.2 q t ft)

end

/-! ## RHEarlySlide -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b i j k m n p q r t u v x y z : X}
variable {h : X}
variable {H A R N : X → X → Prop}

/-- Preimages and reflection of every reading follow before any
    placement test. Saturation adds only names of existing rows. -/
theorem early_slide (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (oe : M o e) :
    Slide Q f (fun x y => ∃ z, M x z ∧ SameRow Q z y) := by
  let A := fun x y => ∃ z, M x z ∧ SameRow Q z y
  have p : ContactForward Q f A := contact_saturate m
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,pair,h⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨H,q,sat⟩ := ge_saturate pair
  obtain ⟨r,orr⟩ := pair.1.1 o
  have zr := (sc_origin pair orr).mp zero
  have oo := sat o r o orr (fun t => ⟨fun h => (zr t h).elim,fun h => (zero t h).elim⟩)
  let N := fun x y => ∃ a b, H a x ∧ A a b ∧ H b y
  obtain ⟨b,surj⟩ := contact_conjugate sym p q
  have on' : N o n := ⟨o,e,oo,⟨e,oe,am_refl⟩,sat _ _ _ h am_refl⟩
  obtain ⟨z,nz⟩ := m.1 n
  have blank := contact_predecessor sym loop zero rot fe run cover nf m oe nz
  have no : A n o := ⟨z,nz,fun t =>
    ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩⟩
  have id {x y z} (xy : N x y) (yz : A y z) : SameRow Q x z :=
    early_cancel sym loop zero rot fe run cover both b p on' no xy yz
  have onto : ∀ y, ∃ x, A x y := by
    intro y
    obtain ⟨x,yx⟩ := b.1 y
    obtain ⟨u,xu⟩ := m.1 x
    exact ⟨x,u,xu,am_rev (id yx ⟨u,xu,am_refl⟩)⟩
  refine ⟨⟨p.1,onto,?_⟩,p.2.2⟩
  intro k x y u v nk xu yv
  refine ⟨p.2.1 nk xu yv,?_⟩
  intro same
  obtain ⟨i,ix⟩ := surj onto x
  obtain ⟨j,jy⟩ := surj onto y
  exact b.2.1 nk ix jy (fun t kt =>
    (id ix xu t).trans ((same t kt).trans (id jy yv t).symm))

end

/-! ## RHEarlyUnique -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b m n t u v x y : X}
variable {g h : X}
variable {R N : X → X → Prop}

/-- Following a forward change by the inverse slide fixes the blank
    if the two changes start there with the same image. -/
theorem early_coincide (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (ma : M o a) (n : Slide Q f N) (na : N o a)
    (mx : M x u) (nx : N x v) : SameRow Q u v := by
  obtain ⟨b,bu⟩ := n.toParallel.onto u
  have rev := parallel_reverse n.toParallel
  have back : ContactForward Q f (fun x y => N y x) :=
    ⟨rev.total,fun nk h g => (rev.compare nk h g).mp,fun h t ft => (n.along h t ft).symm⟩
  have xb := early_cancel sym loop zero rot fe run cover both m back ma na mx bu
  exact pmx_row sym (pmx_of n.toParallel) bu nx (am_rev xb)

/-- A slide in the given direction is fixed on rows by its value
    on the blank. That value can be any common output. -/
theorem early_slides (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : Slide Q f M) (ma : M o a) (n : Slide Q f N) (na : N o a)
    (mx : M x u) (nx : N x v) : SameRow Q u v :=
  early_coincide sym loop zero rot fe run cover both
    ⟨m.toParallel.total,fun nk h g => (m.toParallel.compare nk h g).mp,m.along⟩ ma n na mx nx

end

/-! ## RHEarlyAddLaws -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d m n p t u v x y z : X}
variable {h : X}
variable {R T : X → X → Prop}

/-- The available displacements lie on the reference axis. -/
theorem axis_sum_axis (zero : Origin Q o)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (h : AxisSum Q f o a x u) :
    Aligned Q e a := by
  obtain ⟨_,m,oa,_⟩ := h
  exact (cover a).resolve_left (fun ⟨t,ft,at'⟩ => zero t ((m.along oa t ft).mpr at'))

theorem axis_sum_closed (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (h : AxisSum Q f o a x u) (ex : Aligned Q e x) : Aligned Q e u := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have quiet := hs_axis_quiet sym rot fe zero
    (fun al => hs_closure_axes zero sym (repeat_closure sym loop run) al) off ex
  obtain ⟨_,m,_,xu⟩ := h
  exact (cover u).resolve_left (fun ⟨t,ft,ut⟩ => quiet t ft ((m.along xu t ft).mpr ut))

/-- Conjugate the unit slide by a paired change taking the mark to
    the requested displacement. -/
theorem axis_sum_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (run : Contact.Reproduce Q e) (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) (x : X) : ∃ u, AxisSum Q f o a x u := by
  rcases contact_reach sym loop run ea with blank|⟨_,_,p,ha⟩
  · have oa : SameRow Q o a := fun t => ⟨fun h => (zero t h).elim,fun h => (blank t h).elim⟩
    exact ⟨x,axis_sum_move sym (axis_sum_left o f x) oa am_refl am_refl⟩
  obtain ⟨y,yx⟩ := p.1.2.1 x
  obtain ⟨z,yz⟩ := slide.toParallel.total y
  obtain ⟨u,zu⟩ := p.1.1 z
  have h : AxisSum Q f o e y z := ⟨T,slide,oe,yz⟩
  exact ⟨u,axis_sum_pair sym zero p h ha yx zu⟩

theorem axis_sum_single (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ab : AxisSum Q f o a x u) (ac : AxisSum Q f o a x v) : SameRow Q u v := by
  obtain ⟨_,m,ma,mx⟩ := ab
  obtain ⟨_,n,na,nx⟩ := ac
  exact early_slides sym loop zero rot fe run cover both m ma n na mx nx

/-- Composing two slides proves the associative law, even on an
    input outside the reference direction. -/
theorem axis_sum_join (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ab : AxisSum Q f o a b c) (bx : AxisSum Q f o b x y) (ay : AxisSum Q f o a y z) :
    AxisSum Q f o c x z := by
  obtain ⟨_,m,ma,bc⟩ := ab
  obtain ⟨_,n,nb,xy⟩ := bx
  obtain ⟨u,yu⟩ := m.toParallel.total y
  have uz := axis_sum_single sym loop zero rot fe run cover both ⟨_,m,ma,yu⟩ ay
  exact ⟨_,axis_slide_chain n (axis_slide_sat m),⟨b,nb,c,bc,am_refl⟩,y,xy,u,yu,uz⟩

theorem axis_sum_assoc (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ab : AxisSum Q f o a b c) (bx : AxisSum Q f o b x y) (ay : AxisSum Q f o a y z)
    (cx : AxisSum Q f o c x u) : SameRow Q z u :=
  axis_sum_single sym loop zero rot fe run cover both
    (axis_sum_join sym loop zero rot fe run cover both ab bx ay) cx

/-- Two displacements that cancel the same input agree. -/
theorem axis_sum_cancel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ax : AxisSum Q f o a x o) (bx : AxisSum Q f o b x o) : SameRow Q a b := by
  obtain ⟨_,m,ma,xo⟩ := ax
  obtain ⟨_,n,nb,yo⟩ := bx
  obtain ⟨v,va⟩ := n.toParallel.onto a
  have ov := early_slides sym loop zero rot fe run cover both
    (axis_slide_back m) xo (axis_slide_back n) yo ma va
  exact pmx_row sym (pmx_of n.toParallel) va nb (am_rev ov)

theorem axis_sum_reverse (h : AxisSum Q f o a x u) :
    ∃ d, AxisSum Q f o a d o ∧ AxisSum Q f o d a o ∧ AxisSum Q f o d u x := by
  obtain ⟨_,m,ma,xu⟩ := h
  obtain ⟨d,do'⟩ := m.toParallel.onto o
  exact ⟨d,⟨_,m,ma,do'⟩,⟨_,axis_slide_back m,do',ma⟩,_,axis_slide_back m,do',xu⟩

end

/-! ## RHEarlyAddComm -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b c d m n p q t u v x y z : X}
variable {h : X}
variable {H G A B R N T : X → X → Prop}

/-- A single paired change gives all axial additive inverses. The
    predecessor of the blank under the unit slide fixes this change.
    Commutativity of paired changes transports it to every other row. -/
theorem axis_sum_negation (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) :
    ∃ H G, sc_pair Q H G ∧ ∀ x y, Aligned Q e x → H x y → AxisSum Q f o x y o := by
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => zero t ((slide.along no t ft).mp nt))
  have live : ¬ Origin Q n := by
    intro zn
    have on' : SameRow Q o n := fun t => ⟨fun h => (zero t h).elim,fun h => (zn t h).elim⟩
    exact zero e ((pmx_row sym (pmx_of slide.toParallel) oe no on' e).mp loop)
  obtain ⟨H,G,p,hn⟩ := (contact_reach sym loop run en).resolve_left live
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a :=
    fun al => hs_closure_axes zero sym (repeat_closure sym loop run) al
  have row {x} (zx : Origin Q x) : SameRow Q o x :=
    fun t => ⟨fun h => (zero t h).elim,fun h => (zx t h).elim⟩
  refine ⟨H,G,p,?_⟩
  intro x y ex xy
  rcases contact_reach sym loop run ex with zx|⟨A,B,q,ax⟩
  · exact axis_sum_move sym (axis_sum_left o f o) (row zx) (row ((sc_origin p xy).mp zx)) am_refl
  obtain ⟨b,nb⟩ := q.1.1 n
  obtain ⟨z,oz⟩ := q.1.1 o
  have by' := hs_pencil_commute sym rot fe zero slide oe axes off p q hn nb ax xy
  have xb := axis_sum_pair sym zero q (show AxisSum Q f o e n o from ⟨T,slide,oe,no⟩) ax nb oz
  exact axis_sum_move sym xb am_refl by' (am_rev (row ((sc_origin q oz).mp zero)))

/-- Conjugation by the change above preserves sums. Since it also
    gives inverses, the order of the two summands is immaterial. -/
theorem axis_sum_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ab : AxisSum Q f o a b c) (eb : Aligned Q e b) : AxisSum Q f o b a c := by
  have ea := axis_sum_axis zero cover ab
  have ec := axis_sum_closed sym loop zero rot fe run cover ab eb
  obtain ⟨H,G,p,neg⟩ := axis_sum_negation sym loop zero rot fe run cover slide oe
  obtain ⟨x,ax⟩ := p.1.1 a
  obtain ⟨y,by'⟩ := p.1.1 b
  obtain ⟨z,cz⟩ := p.1.1 c
  have xy := axis_sum_pair sym zero p ab ax by' cz
  obtain ⟨u,au⟩ := axis_sum_total sym loop zero run slide oe ea z
  have oy := axis_sum_join sym loop zero rot fe run cover both (neg _ _ ea ax) xy au
  have uy := axis_sum_single sym loop zero rot fe run cover both oy (axis_sum_left o f y)
  obtain ⟨d,ba⟩ := axis_sum_total sym loop zero run slide oe eb a
  have dz := axis_sum_join sym loop zero rot fe run cover both ba
    (axis_sum_move sym au am_refl am_refl uy) (neg _ _ eb by')
  have dc := axis_sum_cancel sym loop zero rot fe run cover both dz (neg _ _ ec cz)
  exact axis_sum_move sym ba am_refl am_refl dc

/-- Hence two slides in the same direction commute on every row,
    including rows outside the axis. -/
theorem axis_slide_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (m : Slide Q f M) (n : Slide Q f N) (xy : M x y) (yz : N y z) (xu : N x u) (uv : M u v) :
    SameRow Q z v := by
  obtain ⟨a,oa⟩ := m.toParallel.total o
  obtain ⟨b,ob⟩ := n.toParallel.total o
  obtain ⟨c,ac⟩ := n.toParallel.total a
  obtain ⟨d,bd⟩ := m.toParallel.total b
  have ba : AxisSum Q f o b a c := ⟨N,n,ob,ac⟩
  have ab : AxisSum Q f o a b d := ⟨M,m,oa,bd⟩
  have bc := axis_sum_comm sym loop zero rot fe run cover both slide oe ba
    (axis_sum_axis zero cover ab)
  have dc := axis_sum_single sym loop zero rot fe run cover both ab bc
  exact early_slides sym loop zero rot fe run cover both
    (axis_slide_chain m n) ⟨a,oa,ac⟩ (axis_slide_sat (axis_slide_chain n m))
    ⟨d,⟨b,ob,bd⟩,dc⟩ ⟨y,xy,yz⟩ ⟨v,⟨u,xu,uv⟩,am_refl⟩

end

/-! ## RHEarlyCross -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b c d k l m n p q r t u v x y z : X}
variable {h : X}
variable {A B R T : X → X → Prop}

/-- Changing both inputs by the same contact symmetry carries a
    slide to a slide fixing the transported direction. -/
theorem early_push (d : Bridge Q Q R) (fe : R f e) (m : Slide Q f M) :
    Slide Q e (fun x y => ∃ a b, R a x ∧ M a b ∧ R b y) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨a,ax⟩ := d.right x
    obtain ⟨b,ab⟩ := m.toParallel.total a
    obtain ⟨y,by'⟩ := d.left b
    exact ⟨y,a,b,ax,ab,by'⟩
  · intro y
    obtain ⟨b,by'⟩ := d.right y
    obtain ⟨a,ab⟩ := m.toParallel.onto b
    obtain ⟨x,ax⟩ := d.left a
    exact ⟨x,a,b,ax,ab,by'⟩
  · rintro k x y u v nk ⟨a,b,ax,ab,bu⟩ ⟨c,l,cy,cl,lv⟩
    obtain ⟨t,tk⟩ := d.right k
    have nt : ¬ Origin Q t := fun z => nk ((d.origin tk).mp z)
    have cmp := m.toParallel.compare nt ab cl
    exact ⟨fun h => hs_turn_same d tk bu lv (cmp.mp (hs_turn_same d.flip tk ax cy h)),
      fun h => hs_turn_same d tk ax cy (cmp.mpr (hs_turn_same d.flip tk bu lv h))⟩
  rintro x y ⟨a,b,ax,ab,by'⟩
  exact hs_turn_same d fe ax by' (m.along ab)

/-- The first coordinate of any point is reached by a slide of the
    blank. A positive test suffices to construct the representative. -/
theorem early_coordinate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (x : X) :
    ∃ A a, Slide Q f A ∧ A o a ∧ Same Q e x a := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  rcases hs_axis_split sym rot fe zero (hs_closure_axes zero sym (repeat_closure sym loop run))
    off cover x with ⟨t,et,xt⟩|silent
  · obtain ⟨a,ea,xa⟩ := reading_hit sym loop run (frame_direction.mpr (rw_align et)) xt
    obtain ⟨_,A,m,oa,_⟩ := axis_sum_total sym loop zero run slide oe (frame_direction.mp ea) o
    exact ⟨A,a,m,oa,(frame_directional sym).mp xa⟩
  obtain ⟨A,m,oo,_⟩ := axis_sum_left (Q:=Q) o f o
  exact ⟨A,o,m,oo,fun t et =>
    ⟨fun h => (silent t et h).elim,fun h => (zero t h).elim⟩⟩

/-- Rotate a first-coordinate slide to obtain the second coordinate.
    The common starting point is any chosen blank. -/
theorem early_coordinate_other (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (x : X) :
    ∃ B b, Slide Q e B ∧ B o b ∧ Same Q f x b := by
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨u,ux⟩ := rot.1.right x
  obtain ⟨A,a,m,oa,ua⟩ := early_coordinate sym loop zero rot fe run cover slide oe u
  obtain ⟨r,ro⟩ := rot.1.right o
  have zr := (rot.1.origin ro).mpr zero
  have er : SameRow Q o r := fun t =>
    ⟨fun q => (zero t q).elim,fun q => (zr t q).elim⟩
  obtain ⟨v,rv⟩ := m.toParallel.total r
  have av := pmx_row sym (pmx_of m.toParallel) oa rv er
  obtain ⟨b,vb⟩ := rot.1.left v
  have uv : Same Q e u v := fun t et => (ua t et).trans (av t)
  exact ⟨_,b,early_push rot.1 fe m,⟨r,v,ro,rv,vb⟩,hs_turn_same rot.1 nf ux vb (rsl_read sym p h uv)⟩

/-- Compose the two slides. Together they carry the blank onto the
    requested point, including the chosen output name. -/
theorem early_cross_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) (x : X) :
    ∃ A B, Slide Q f A ∧ Slide Q e B ∧ Chain A B o x := by
  obtain ⟨A,a,m,oa,xa⟩ := early_coordinate sym loop zero rot fe run cover slide oe x
  obtain ⟨B,b,n,ob,xb⟩ := early_coordinate_other sym loop zero rot fe run cover slide oe x
  obtain ⟨v,av⟩ := n.toParallel.total a
  have live : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have bv := (n.toParallel.compare live ob av).mp (m.along oa)
  have xv := both x v
    ((frame_directional sym).mpr (fun t et => (xa t et).trans (n.along av t et)))
    ((frame_directional sym).mpr (fun t ft => (xb t ft).trans (bv t ft)))
  exact ⟨A,_,m,axis_slide_sat n,a,oa,v,av,am_rev xv⟩

end

/-! ## RHEarlyAcross -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o f b c d m n p t u v x y z : X}
variable {A B R T : X → X → Prop}

/-- A common transverse reading can be subtracted. The remaining
    points lie on the marked axis, where a single live test separates. -/
theorem early_separate_f (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (pe : Q p e) : Generation.Separates Q f p := by
  intro x y fx px
  obtain ⟨B,b,n,ob,xb⟩ := early_coordinate_other sym loop zero rot fe run cover slide oe x
  obtain ⟨u,ux⟩ := n.toParallel.onto x
  obtain ⟨v,vy⟩ := n.toParallel.onto y
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have np : ¬ Origin Q p := fun z => z e pe
  have uo := (n.toParallel.compare nf ux ob).mpr xb
  have vo := (n.toParallel.compare nf vy ob).mpr
    (fun t ft => (fx t ft).symm.trans (xb t ft))
  have eu := (cover u).resolve_left (fun ⟨t,ft,ut⟩ => zero t ((uo t ft).mp ut))
  have ev := (cover v).resolve_left (fun ⟨t,ft,vt⟩ => zero t ((vo t ft).mp vt))
  exact pmx_row sym (pmx_of n.toParallel) ux vy
    (early_conj_line sym loop run (sym _ _ pe) eu ev ((n.toParallel.compare np ux vy).mpr px))

/-- One live diagonal allows two arbitrary readings to be crossed.
    Translate the first point back to the blank, find the second
    reading there, and return by the same translation. -/
theorem early_cross_perp (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ce : Q c e) (cd : R c d) (live : ¬ RawRead Q e c c o) : Generation.Crossing Q d c := by
  have run := ((raw_whole sym loop).mp whole).1
  have nc : ¬ Origin Q c := fun z => z e ce
  have nd : ¬ Origin Q d := fun z => nc ((rot.1.origin cd).mpr z)
  intro x y
  obtain ⟨A,B,m,n,ox⟩ := early_cross_total sym loop zero rot fe run cover both slide oe x
  have p := chain_parallel m.toParallel n.toParallel
  obtain ⟨u,uy⟩ := p.onto y
  obtain ⟨z,uz,oz⟩ := early_perp_read sym loop zero rot fe whole cover ce cd live u
  obtain ⟨v,zv⟩ := p.total z
  exact ⟨v,(p.compare nd ox zv).mp oz,
    (p.compare nc zv uy).mp (fun t ct => (uz t ct).symm)⟩

end

/-! ## RHEarlyCrossComm -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b c d i j m n p q r s t u v x y z : X}
variable {h : X}
variable {A B R N T : X → X → Prop}

/-- Pulling two slides back through the perpendicular symmetry
    transfers commutativity to the other direction. -/
theorem early_other_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (m : Slide Q e M) (n : Slide Q e N) (xy : M x y) (yz : N y z)
    (xu : N x u) (uv : M u v) : SameRow Q z v := by
  obtain ⟨a,ax⟩ := rot.1.right x
  obtain ⟨b,by'⟩ := rot.1.right y
  obtain ⟨c,cz⟩ := rot.1.right z
  obtain ⟨d,du⟩ := rot.1.right u
  obtain ⟨i,iv⟩ := rot.1.right v
  apply (ir_push_row rot.1 cz iv).mp
  exact axis_slide_comm sym loop zero rot fe run cover both slide oe
    (early_push rot.1.flip fe m) (early_push rot.1.flip fe n)
    ⟨x,y,ax,xy,by'⟩ ⟨y,z,by',yz,cz⟩ ⟨x,u,ax,xu,du⟩ ⟨u,v,du,uv,iv⟩

/-- Test the two compositions at the first direction. The two
    second-coordinate slides drop out of this comparison. -/
theorem early_cross_first (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (a : Slide Q f A) (b : Slide Q e B) (m : Slide Q f M) (n : Slide Q e N)
    (xy : Chain A B x y) (yz : Chain M N y z) (xu : Chain M N x u) (uv : Chain A B u v) :
    Same Q e z v := by
  obtain ⟨i,xi,iy⟩ := xy
  obtain ⟨j,yj,jz⟩ := yz
  obtain ⟨p,xp,pu⟩ := xu
  obtain ⟨q,uq,qv⟩ := uv
  obtain ⟨r,ir⟩ := m.toParallel.total i
  obtain ⟨s,ps⟩ := a.toParallel.total p
  have rs := axis_slide_comm sym loop zero rot fe run cover both slide oe a m xi ir xp ps
  have ne : ¬ Origin Q e := fun h => h e loop
  have rj := (m.toParallel.compare ne ir yj).mp (b.along iy)
  have sq := (a.toParallel.compare ne ps uq).mp (n.along pu)
  exact fun t et =>
    ((rj t et).trans (n.along jz t et)).symm.trans
      ((rs t).trans ((sq t et).trans (b.along qv t et)))

/-- The transverse test sees just the other two slides.
    Together the readings prove the equality of rows. -/
theorem early_cross_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (a : Slide Q f A) (b : Slide Q e B) (m : Slide Q f M) (n : Slide Q e N)
    (xy : Chain A B x y) (yz : Chain M N y z) (xu : Chain M N x u) (uv : Chain A B u v) :
    SameRow Q z v := by
  have first := early_cross_first sym loop zero rot fe run cover both slide oe a b m n xy yz xu uv
  refine both z v ((frame_directional sym).mpr first) ((frame_directional sym).mpr ?_)
  obtain ⟨i,xi,iy⟩ := xy
  obtain ⟨j,yj,jz⟩ := yz
  obtain ⟨p,xp,pu⟩ := xu
  obtain ⟨q,uq,qv⟩ := uv
  obtain ⟨r,xr⟩ := b.toParallel.total x
  obtain ⟨s,xs⟩ := n.toParallel.total x
  obtain ⟨c,rc⟩ := n.toParallel.total r
  obtain ⟨d,sd⟩ := b.toParallel.total s
  have cd := early_other_comm sym loop zero rot fe run cover both slide oe b n xr rc xs sd
  have nf : ¬ Origin Q f := fun h => (rot.1.origin fe).mp h e loop
  have ry := (b.toParallel.compare nf xr iy).mp (a.along xi)
  have su := (n.toParallel.compare nf xs pu).mp (m.along xp)
  have cz := (n.toParallel.compare nf rc jz).mp
    (fun t ft => (ry t ft).trans (m.along yj t ft))
  have dv := (b.toParallel.compare nf sd qv).mp
    (fun t ft => (su t ft).trans (a.along uq t ft))
  exact fun t ft => (cz t ft).symm.trans ((cd t).trans (dv t ft))

end

/-! ## RHEarlyIndependent -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a c d i j l m n p q r t u v x y z : X}
variable {h : X}
variable {H G A B R T : X → X → Prop}

/-- The unit direction and the perpendicular of any contact of the
    unit separate all rows. -/
theorem early_unit_perp (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (ce : Q c e) (cd : R c d) :
    Generation.Separates Q e d := by
  intro x y ex dx
  obtain ⟨u,ux⟩ := rot.1.right x
  obtain ⟨v,vy⟩ := rot.1.right y
  exact (ir_push_row rot.1 ux vy).mp (early_separate_f sym loop zero rot fe run cover slide oe ce
    (hs_turn_same rot.1.flip fe ux vy ex) (hs_turn_same rot.1.flip cd ux vy dx))

/-- A point missed by c and its perpendicular is blank when the
    diagonal at c is live. Any positive marked reading would put
    the point in the paired orbit of c, contradicting that diagonal. -/
theorem early_perp_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e)
    (ce : Q c e) (cd : R c d) (live : ¬ RawRead Q e c c o)
    (cx : Same Q c x o) (dx : Same Q d x o) : SameRow Q x o := by
  have sep : Generation.Separates Q e d := early_unit_perp sym loop zero rot fe run cover slide oe ce cd
  refine sep ?_ dx
  intro t et
  refine ⟨?_,fun q => (zero t q).elim⟩
  intro xt
  obtain ⟨a,ea,xa⟩ := reading_hit sym loop run (frame_direction.mpr (rw_align et)) xt
  have read := (frame_directional sym).mp xa
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp ea)).resolve_left
    (fun z => z t ((read t et).mp xt))
  obtain ⟨w,cw⟩ := p.1.1 c
  have wa := hs_pair_same sym (rb_shift_back p) cw h (rb_shift_meet sym ce loop)
  have silent : sx_quiet Q d w :=
    oc_quiet sym p cw (fun l dl => hs_perp_line rot cd (rw_align dl))
  have xw := sep (fun l el => (read l el).trans (wa l el).symm) (fun l dl =>
    ⟨fun q => (zero l ((dx l dl).mp q)).elim,fun q => (silent l dl q).elim⟩)
  obtain ⟨v,ov⟩ := p.1.1 o
  have zv := (sc_origin p ov).mp zero
  have co : Same Q c c o := hs_pair_same sym p cw ov (fun l cl =>
    ⟨fun q => (zero l ((cx l cl).mp ((xw l).mpr q))).elim,fun q => (zv l q).elim⟩)
  apply False.elim
  apply live
  refine ⟨.inr (fun ⟨l,_,ol⟩ => zero l ol),?_,.inl zero⟩
  intro H G r i j ci _
  have line := (r.1.2.2 ci c).mp (.inl (fun _ => Iff.rfl))
  exact ⟨fun hit => (zero i (((frame_directional sym).mpr co i line).mp (sym _ _ hit))).elim,
    fun hit => (zero j (sym _ _ hit)).elim⟩

/-- A pair of points sharing both readings can be translated back
    to a point missed by both directions and the blank itself. -/
theorem early_perp_separate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ce : Q c e) (cd : R c d) (live : ¬ RawRead Q e c c o) :
    Generation.Separates Q c d := by
  intro x y cx dx
  obtain ⟨A,B,m,n,oy⟩ := early_cross_total sym loop zero rot fe run cover both slide oe y
  have p := chain_parallel m.toParallel n.toParallel
  obtain ⟨u,ux⟩ := p.onto x
  have nc : ¬ Origin Q c := fun z => z e ce
  have nd : ¬ Origin Q d := fun z => nc ((rot.1.origin cd).mpr z)
  have uo := early_perp_blank sym loop zero rot fe run cover slide oe ce cd live
    ((p.compare nc ux oy).mpr cx) ((p.compare nd ux oy).mpr dx)
  exact pmx_row sym (pmx_of p) ux oy uo

/-- Arbitrary readings in the two directions are jointly realized
    and they determine a unique row. -/
theorem early_perp_coordinates (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ce : Q c e) (cd : R c d) (live : ¬ RawRead Q e c c o) :
    Generation.Crossing Q c d ∧ Generation.Separates Q c d := by
  have run := ((raw_whole sym loop).mp whole).1
  refine ⟨?_,early_perp_separate sym loop zero rot fe run cover both slide oe ce cd live⟩
  intro x y
  obtain ⟨z,yz,zx⟩ := early_cross_perp sym loop zero rot fe whole cover both slide oe ce cd live y x
  exact ⟨z,fun t ct => (zx t ct).symm,fun t dt => (yz t dt).symm⟩

end

/-! ## RHEarlyBasis -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i p q r t u v x y z : X}
variable {h : X}
variable {H G R T : X → X → Prop}

/-- A comparison on any paired preimage of the first direction
    tests every live point along that direction. -/
theorem early_basis_first (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xe : Q x e) (p : sc_pair Q H G) (cx : H c x)
    (read : Contact.Match Q c u c v) : Same Q x u v := by
  intro t xt
  have test (nt : ¬ Origin Q t) : Q t u ↔ Q t v := by
    obtain ⟨_,_,q,h⟩ := early_line_motion sym loop zero rot fe run cover xe (rw_align xt) nt
    exact read _ _ (repeat_paired.mpr (sc_join p q)) t t ⟨x,cx,h⟩ ⟨x,cx,h⟩
  exact ⟨fun a => sym _ _ ((test (fun z => z u (sym _ _ a))).mp (sym _ _ a)),
    fun b => sym _ _ ((test (fun z => z v (sym _ _ b))).mpr (sym _ _ b))⟩

/-- Pull a test along the perpendicular direction back to the
    first direction, then transport the paired action itself. -/
theorem early_basis_second (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xe : Q x e) (p : sc_pair Q H G) (cx : H c x) (cd : R c d) (xy : R x y)
    (read : Contact.Match Q d u d v) : Same Q y u v := by
  intro t yt
  obtain ⟨i,it⟩ := rot.1.right t
  have line := (ir_aligned rot.1 xy it).mpr (rw_align yt)
  have test (nt : ¬ Origin Q t) : Q t u ↔ Q t v := by
    obtain ⟨_,_,q,h⟩ := early_line_motion sym loop zero rot fe run cover xe line
      (fun z => nt ((rot.1.origin it).mp z))
    have r := ir_pair rot.1 (sc_join p q)
    exact read _ _ (repeat_paired.mpr r) t t ⟨c,i,cd,it,x,cx,h⟩ ⟨c,i,cd,it,x,cx,h⟩
  exact ⟨fun a => sym _ _ ((test (fun z => z u (sym _ _ a))).mp (sym _ _ a)),
    fun b => sym _ _ ((test (fun z => z v (sym _ _ b))).mpr (sym _ _ b))⟩

/-- The two comparisons on a rescaled point and its perpendicular
    already determine every row. -/
theorem early_basis_separate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False)
    (xe : Q x e) (p : sc_pair Q H G) (cx : H c x) (cd : R c d) :
    ∀ {u v}, Contact.Match Q c u c v → Contact.Match Q d u d v → SameRow Q u v := by
  intro u v first second
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨y,xy⟩ := rot.1.left x
  have sep : Generation.Separates Q x y := (early_perp_coordinates sym loop zero rot fe whole cover both slide oe
    xe xy (fun h => diag x o xe h zero)).2
  exact sep (early_basis_first sym loop zero rot fe run cover xe p cx first)
    (early_basis_second sym loop zero rot fe run cover xe p cx cd xy second)

end

/-! ## RHEarlySum -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b c i j k m n p q t u v x y z : X}
variable {h : X}
variable {A B R N T : X → X → Prop}

/-- Read a sum using a pair of slides in the two marked directions.
    The same composite takes the blank to x and y to its output. -/
def CrossSum (Q : X → X → Prop) (e f o x y z : X) : Prop :=
  ∃ A B, Slide Q f A ∧ Slide Q e B ∧ Chain A B o x ∧ Chain A B y z

theorem early_sum_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) (x y : X) :
    ∃ z, CrossSum Q e f o x y z := by
  obtain ⟨A,B,a,b,ox⟩ := early_cross_total sym loop zero rot fe run cover both slide oe x
  obtain ⟨z,yz⟩ := (chain_parallel a.toParallel b.toParallel).total y
  exact ⟨z,A,B,a,b,ox,yz⟩

theorem early_sum_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (xy : CrossSum Q e f o x y z) (yx : CrossSum Q e f o y x u) :
    SameRow Q z u := by
  obtain ⟨_,_,a,b,ox,yz⟩ := xy
  obtain ⟨_,_,m,n,oy,xu⟩ := yx
  exact early_cross_comm sym loop zero rot fe run cover both slide oe m n a b oy yz ox xu

theorem early_sum_single (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (xy : CrossSum Q e f o x y z) (xy' : CrossSum Q e f o x y u) :
    SameRow Q z u := by
  obtain ⟨_,yx⟩ := early_sum_total sym loop zero rot fe run cover both slide oe y x
  exact am_trans (early_sum_comm sym loop zero rot fe run cover both slide oe xy yx)
    (am_rev (early_sum_comm sym loop zero rot fe run cover both slide oe xy' yx))

/-- At any fixed first point a single composite works for all
    second points. This proves preservation and reflection of every
    live directional reading. -/
theorem early_sum_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (nk : ¬ Origin Q k) (xy : CrossSum Q e f o x y z) (xu : CrossSum Q e f o x u v) :
    Same Q k y u ↔ Same Q k z v := by
  obtain ⟨A,B,a,b,ox,yz⟩ := xy
  have c := chain_parallel a.toParallel b.toParallel
  obtain ⟨w,uw⟩ := c.total u
  have wv := early_sum_single sym loop zero rot fe run cover both slide oe ⟨A,B,a,b,ox,uw⟩ xu
  exact (c.compare nk yz uw).trans
    ⟨fun h t kt => (h t kt).trans (wv t),fun h t kt => (h t kt).trans (wv t).symm⟩

/-- Every blank name is a two-sided neutral input. -/
theorem early_sum_zero (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (blank : Origin Q a) (x : X) : CrossSum Q e f o a x x ∧ CrossSum Q e f o x a x := by
  have oa : SameRow Q o a := fun t =>
    ⟨fun h => (zero t h).elim,fun h => (blank t h).elim⟩
  obtain ⟨A,m,oa',xx⟩ := axis_sum_move sym (axis_sum_left o f x) oa am_refl am_refl
  have id : Slide Q e Eq := by
    refine ⟨⟨fun y => ⟨y,rfl⟩,fun y => ⟨y,rfl⟩,?_⟩,?_⟩
    · rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl
    rintro _ _ rfl _ _
    exact Iff.rfl
  refine ⟨⟨A,Eq,m,id,⟨a,oa',rfl⟩,x,xx,rfl⟩,?_⟩
  obtain ⟨M,N,p,q,i,oi,ix⟩ := early_cross_total sym loop zero rot fe run cover both slide oe x
  obtain ⟨j,aj⟩ := p.toParallel.total a
  obtain ⟨y,jy⟩ := q.toParallel.total j
  have ij := pmx_row sym (pmx_of p.toParallel) oi aj oa
  have xy := pmx_row sym (pmx_of q.toParallel) ix jy ij
  exact ⟨M,_,p,axis_slide_sat q,⟨i,oi,x,ix,am_refl⟩,j,aj,y,jy,am_rev xy⟩

end

/-! ## RHEarlyProbe -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d k t u v x y z : X}
variable {A B R T : X → X → Prop}

/-- All contacts along a direction respect the constructed addition.
    The two inputs are compared by commuting the translations once. -/
theorem early_probe (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) : ProbeSum Q (CrossSum Q e f o) := by
  refine ⟨early_sum_total sym loop zero rot fe run cover both slide oe,
    fun blank => early_sum_zero sym loop zero rot fe run cover both slide oe blank,?_⟩
  intro k x u y v z w nk xu yv xy uv
  obtain ⟨c,uy⟩ := early_sum_total sym loop zero rot fe run cover both slide oe u y
  obtain ⟨d,yx⟩ := early_sum_total sym loop zero rot fe run cover both slide oe y x
  obtain ⟨a,yu⟩ := early_sum_total sym loop zero rot fe run cover both slide oe y u
  have zd := early_sum_comm sym loop zero rot fe run cover both slide oe xy yx
  have ac := early_sum_comm sym loop zero rot fe run cover both slide oe yu uy
  have da := (early_sum_read sym loop zero rot fe run cover both slide oe nk yx yu).mp xu
  have cw := (early_sum_read sym loop zero rot fe run cover both slide oe nk uy uv).mp yv
  exact fun t kt => (zd t).trans ((da t kt).trans ((ac t).trans (cw t kt)))

/-- Given the first argument, the second can be solved from any
    output, and agreement in each live direction is reflected. -/
theorem early_reversible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) :
    Seed.Reversible Q (CrossSum Q e f o) := by
  refine ⟨early_probe sym loop zero rot fe run cover both slide oe,?_,
    fun nk xy xu => (early_sum_read sym loop zero rot fe run cover both slide oe nk xy xu).mpr⟩
  intro x z
  obtain ⟨A,B,a,b,ox⟩ := early_cross_total sym loop zero rot fe run cover both slide oe x
  obtain ⟨y,yz⟩ := (chain_parallel a.toParallel b.toParallel).onto z
  exact ⟨y,A,B,a,b,ox,yz⟩

end

/-! ## RHReadingUnit -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e a b j l p q r t x y : X}
variable {h : X}
variable {A : X → X → Prop}

/-- On the reference direction agreement at all reachable tests
    fixes the full row, even if its name need not be unique. -/
theorem raw_unique (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (l : RawRead Q e x y a) (r : RawRead Q e x y b) :
    Contact.Row Q a b := by
  have same := raw_agree sym loop run (raw_chain (raw_flip l.2.1) r.2.1)
  rcases contact_reach sym loop run (frame_direction.mp l.1) with za|⟨_,_,p,h⟩
  · rcases contact_reach sym loop run (frame_direction.mp r.1) with zb|⟨_,_,p,h⟩
    · exact fun t => ⟨fun q => (za t q).elim,fun q => (zb t q).elim⟩
    obtain ⟨t,et⟩ := p.2.1.1 e
    have along := frame_direction.mpr ((p.2.1.2.2 et e).mp am_unit)
    exact (za t ((same t along).mpr ((p.2.2 h et).mp loop))).elim
  obtain ⟨t,et⟩ := p.2.1.1 e
  have along := frame_direction.mpr ((p.2.1.2.2 et e).mp am_unit)
  have live := (p.2.2 h et).mp loop
  have ab := total_aligned_flip ((p.1.2.2 h b).mp (total_aligned_flip (frame_direction.mp r.1)))
  exact ge_touch ab live ((same t along).mp live)

/-- Reversing a cell reverses its reading by the same operation on
    the reference direction. The operation squares to the identity
    on rows. No scalar involution is supplied. -/
theorem raw_involution (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ea : Contact.A Q e a) :
    ∃ b, RawRead Q e a e b ∧ RawRead Q e b e a ∧
      ∀ x y, RawRead Q e x y a ↔ RawRead Q e y x b := by
  obtain ⟨b,ab⟩ := raw_axis_total sym loop run ea (.inl (fun _ => Iff.rfl))
  have ba := raw_of_match sym loop run ea (raw_flip (raw_transpose sym ab.2.1))
  exact ⟨b,ab,ba,fun _ _ =>
    ⟨fun h => raw_of_match sym loop run ab.1 (raw_chain (raw_transpose sym h.2.1) ab.2.1),
      fun h => raw_of_match sym loop run ea (raw_chain (raw_transpose sym h.2.1) ba.2.1)⟩⟩

/-- Requiring all cells to return entails the old representative
    requirement. Only cells with the mark in the first slot are used. -/
theorem raw_projection (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (all : WholeReading Q e) (x : X) :
    ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp all
  obtain ⟨a,h⟩ := total e x
  exact ⟨a,h.1,raw_agree sym loop run h.2.1⟩

/-- The original contact relation is the exact unit fibre of the
    returned table, before any choice of coordinates. -/
theorem raw_contact (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (all : WholeReading Q e) (x y : X) : Q x y ↔ RawRead Q e x y e := by
  have read (a : X) (h : RawRead Q e x y a) : Q x y ↔ Q e a :=
    h.2.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) x e rfl rfl
  refine ⟨?_,fun h => (read e h).mpr loop⟩
  intro hit
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp all
  obtain ⟨a,h⟩ := total x y
  have same := ge_touch (frame_direction.mp h.1) loop (sym _ _ ((read a h).mp hit))
  apply raw_of_match sym loop run (.inl (fun _ => Iff.rfl))
  exact fun _ _ p _ j xi ej => (h.2.1 _ _ p _ j xi ej).trans (rw_column sym same).symm

end

/-! ## RHEarlyAdjoint -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b i j p q r t u x y z : X}
variable {g h : X}
variable {H G A : X → X → Prop}

/-- Renaming an output within its row leaves the reported reading intact. -/
theorem early_rename (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (r : RawRead Q e x y a) (ab : SameRow Q a b) :
    RawRead Q e x y b := by
  apply raw_of_match sym loop run (frame_direction.mpr (am_along (frame_direction.mp r.1) ab))
  exact fun _ _ p _ _ xi ej => (r.2.1 _ _ p _ _ xi ej).trans (rw_column sym ab)

/-- Apply the inverse first change to the two reference cells.
    Their shared hit identifies the reading with the preimage under
    the second change. The changes need not commute. -/
theorem early_adjoint (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (p : sc_pair Q H G) (ea : H e a) (be : G b e) :
    RawRead Q e a e b := by
  have dir := (p.1.2.2 ea e).mp am_unit
  obtain ⟨z,read⟩ := raw_axis_total sym loop run (frame_direction.mpr dir)
    (.inl (fun _ => Iff.rfl))
  obtain ⟨j,je⟩ := p.1.2.1 e
  have jz := (read.2.1 _ _ (repeat_paired.mpr (rb_shift_back p)) e j ea je).mp loop
  have jb := (p.2.2 je be).mpr loop
  have zb := (p.2.1.2.2 be z).mpr (total_aligned_flip (frame_direction.mp read.1))
  exact early_rename sym loop run read (ge_touch zb (sym _ _ jz) (sym _ _ jb))

theorem early_reflect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (off : ¬ ∀ y, Contact.A Q e y) (p : pmv_pair Q H G) : sc_pair Q H G :=
  rw_motion_reflect sym (fun a => hs_closure_axes zero sym (repeat_closure sym loop run) a)
    (fun h => off (fun _ => frame_direction.mpr (h _))) p

/-- The adjoint graph used by the original arithmetic is the unit
    column of the reading, restricted to its reference direction. -/
theorem early_star_iff (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (off : ¬ ∀ y, Contact.A Q e y) :
    am_star Q e o a b ↔ Contact.A Q e a ∧ RawRead Q e a e b := by
  constructor
  · rintro (⟨ao,bo⟩|⟨H,G,p,ea,be⟩)
    · have za : Origin Q a := fun t h => zero t ((ao t).mp h)
      have zb : Origin Q b := fun t h => zero t ((bo t).mp h)
      refine ⟨.inr (fun ⟨t,_,q⟩ => za t q),.inr (fun ⟨t,_,q⟩ => zb t q),?_,.inl zb⟩
      intro H G pair i j ai _
      have zi := (sc_origin (repeat_paired.mp pair) ai).mp za
      exact ⟨fun h => (zi e h).elim,fun h => (zb j (sym _ _ h)).elim⟩
    have q := early_reflect sym loop run zero off p
    exact ⟨frame_direction.mpr ((q.1.2.2 ea e).mp am_unit),early_adjoint sym loop run q ea be⟩
  rintro ⟨ea,r⟩
  rcases contact_reach sym loop run (frame_direction.mp ea) with za|⟨_,_,p,h⟩
  · have zb : Origin Q b := by
      rcases r.2.2 with z|⟨_,_,i,q,ai,ie⟩
      · exact z
      exact ((sc_origin (repeat_paired.mp q) ai).mp za e ie).elim
    have row {u} (z : Origin Q u) : SameRow Q u o :=
      fun t => ⟨fun g => (z t g).elim,fun g => (zero t g).elim⟩
    exact .inl ⟨row za,row zb⟩
  obtain ⟨j,je⟩ := p.2.1.2.1 e
  have jb := raw_unique sym loop run (early_adjoint sym loop run p h je) r
  obtain ⟨_,q,sat⟩ := ge_saturate (rb_shift_back (sc_swap sym p))
  exact .inr ⟨_,_,pmv_of (sc_swap sym (rb_shift_back q)),h,sat _ _ _ je jb⟩

end

/-! ## RHEarlyConjPoint -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b c d i j k m n p q t u v x y z : X}
variable {h : X}
variable {H G U V R N : X → X → Prop}

/-- Locate an axial value and its adjoint as the two readings of
    one point. All such points are silent on the perpendicular of
    the translated transverse mark. -/
theorem early_conj_point (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (fp : N f p) (pd : R p d) (ea : Aligned Q e a) :
    ∃ b x y, RawRead Q e a e b ∧ R x y ∧ Same Q e a x ∧ Same Q e b y ∧ Same Q d x o := by
  rcases contact_reach sym loop run ea with za|⟨H,G,h,k⟩
  · obtain ⟨y,oy⟩ := rot.1.left o
    have zy := (rot.1.origin oy).mp zero
    refine ⟨o,o,y,⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),?_,.inl zero⟩,oy,?_,?_,fun _ _ => Iff.rfl⟩
    · intro U V pair i j ai _
      have zi := (sc_origin (repeat_paired.mp pair) ai).mp za
      exact ⟨fun q => (zi e q).elim,fun q => (zero j (sym _ _ q)).elim⟩
    · exact fun t _ => ⟨fun q => (za t q).elim,fun q => (zero t q).elim⟩
    exact fun t _ => ⟨fun q => (zero t q).elim,fun q => (zy t q).elim⟩
  obtain ⟨b,be⟩ := h.2.1.2.1 e
  obtain ⟨c,fc⟩ := h.1.1 f
  obtain ⟨i,ci⟩ := rot.1.left c
  obtain ⟨x,px⟩ := h.1.1 p
  obtain ⟨y,xy⟩ := rot.1.left x
  have ne : ¬ Origin Q e := fun z => z e loop
  have of' : Same Q e o f := fun t et =>
    ⟨fun q => (zero t q).elim,fun q => (hs_perp_line rot fe (rw_align et) q).elim⟩
  have ep := (slide.toParallel.compare ne oe fp).mp of'
  have ax := hs_pair_same sym (rb_shift_back h) k px ep
  have cx := hs_pair_same sym (rb_shift_back h) fc px (slide.along fp)
  have iy := hs_turn_same rot.1 fe ci xy cx
  have ib := early_conj_motion sym loop zero rot fe slide oe run h fc fe ci be
  have silent := oc_quiet sym h px (fun t dt => hs_perp_line rot pd (rw_align dt))
  exact ⟨b,x,y,early_adjoint sym loop run h k be,xy,ax,
    fun t et => (ib t).symm.trans (iy t et),
    fun t dt => ⟨fun q => (silent t dt q).elim,fun q => (zero t q).elim⟩⟩

/-- Return through the perpendicular motion after changing the
    transverse coordinate. The other reading is preserved. -/
theorem early_conj_along (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : Slide Q f M) (xu : R x u) (yv : R y v) (uv : M u v) :
    Same Q e x y := by
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nz : ¬ Origin Q n := fun z => (rot.1.origin fe).mp ((rot.1.origin nf).mp z) e loop
  obtain ⟨_,_,q,h⟩ := (contact_reach sym loop run en).resolve_left nz
  exact rsl_read sym (rb_shift_back q) h (hs_turn_same rot.1.flip nf xu yv (m.along uv))

end

/-! ## RHEarlyConjRead -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a i j k m p q t u x y z : X}
variable {h : X}
variable {H G A R : X → X → Prop}

/-- The transverse reference has the same unit test. Every live
    test in its direction is reached by moving a reference test
    through the perpendicular motion. -/
theorem early_transverse_agree (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (m : Contact.Match Q f x f y) : Same Q f x y := by
  intro t ft
  obtain ⟨u,tu⟩ := rot.1.left t
  have eu := (ir_aligned rot.1 fe tu).mp (rw_align ft)
  rcases contact_reach sym loop run eu with z|⟨H,_,p,h⟩
  · have blank := (rot.1.origin tu).mpr z
    exact ⟨fun q => (blank x (sym _ _ q)).elim,fun q => (blank y (sym _ _ q)).elim⟩
  have ht : ir_push (fun i j => R j i) H f t := ⟨e,u,fe,tu,h⟩
  have hit := m _ _ (repeat_paired.mpr (ir_pair rot.1.flip p)) t t ht ht
  exact ⟨fun q => sym _ _ (hit.mp (sym _ _ q)),fun q => sym _ _ (hit.mpr (sym _ _ q))⟩

/-- Along the unit direction every point contacting e reads
    exactly the same values as e itself. -/
theorem early_unit_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (xe : Q x e) (ea : Contact.A Q e a) :
    Contact.Match Q x a e a := by
  have run := ((raw_whole sym loop).mp whole).1
  rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,h,k⟩
  · exact fun _ _ _ i j _ _ =>
      ⟨fun q => (z i (sym _ _ q)).elim,fun q => (z j (sym _ _ q)).elim⟩
  have read := (raw_contact sym loop whole x e).mp xe
  exact raw_second read.2.1 (rb_shift_back (sc_swap sym h)) k k

/-- At any contact of e, the reading of a cell is precisely the
    reference representative of its second input in that direction. -/
theorem early_contact_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xe : Q x e) (ea : Contact.A Q e a) : RawRead Q e x y a ↔ Same Q x y a := by
  have run := ((raw_whole sym loop).mp whole).1
  have unit := early_unit_match sym loop whole xe ea
  constructor
  · intro read t xt
    have m := raw_chain read.2.1 (raw_flip unit)
    have test (nt : ¬ Origin Q t) : Q y t ↔ Q a t := by
      obtain ⟨_,_,p,h⟩ := early_line_motion sym loop zero rot fe run cover xe (rw_align xt) nt
      have eq := m _ _ (repeat_paired.mpr p) t t h h
      exact ⟨fun q => sym _ _ (eq.mp (sym _ _ q)),fun q => sym _ _ (eq.mpr (sym _ _ q))⟩
    exact ⟨fun q => (test (fun z => z y (sym _ _ q))).mp q,
      fun q => (test (fun z => z a (sym _ _ q))).mpr q⟩
  intro same
  apply raw_of_match sym loop run ea
  intro H G p i j xi ej
  have along := ((repeat_paired.mp p).1.2.2 xi x).mp am_unit
  exact (hs_read_aligned sym same along).trans (unit H G p i j xi ej)

end

/-! ## RHEarlyConjShift -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {g h : X}
variable {G R N : X → X → Prop}

/-- Move one component, turn, move the other component and turn
    back. Each of the two readings follows its own slide. -/
theorem early_conj_shift (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : Slide Q f M) (n : Slide Q f N)
    (xy : R x y) (ax : Same Q e a x) (by' : Same Q e b y) (ac : M a c) (bk : N b k) :
    ∃ z w, R z w ∧ Same Q e c z ∧ Same Q e k w ∧ ∃ i j, M x i ∧ R i j ∧ N j w := by
  obtain ⟨i,xi⟩ := m.toParallel.total x
  obtain ⟨j,ij⟩ := rot.1.left i
  obtain ⟨w,jw⟩ := n.toParallel.total j
  obtain ⟨z,zw⟩ := rot.1.right w
  have ne : ¬ Origin Q e := fun q => q e loop
  have ci := (m.toParallel.compare ne ac xi).mp ax
  have iz := early_conj_along sym loop rot fe run cover n ij zw jw
  have yj := hs_turn_same rot.1 fe xy ij (m.along xi)
  have bj : Same Q e b j := fun t et => (by' t et).trans (yj t et)
  exact ⟨z,w,zw,fun t et => (ci t et).trans (iz t et),
    (n.toParallel.compare ne bk jw).mp bj,i,j,xi,ij,jw⟩

/-- The combined change preserves agreement in every live
    direction, including the one perpendicular to the corner. -/
theorem early_conj_parallel (rot : hs_perp_motion Q R)
    (m : Slide Q f M) (n : Slide Q f N) (nd : ¬ Origin Q d)
    (zw : R z w) (uv : R u v)
    (xz : ∃ i j, M x i ∧ R i j ∧ N j w)
    (yu : ∃ i j, M y i ∧ R i j ∧ N j v)
    (xy : Same Q d x y) : Same Q d z u := by
  obtain ⟨i,j,xi,ij,jw⟩ := xz
  obtain ⟨k,l,yk,kl,lv⟩ := yu
  obtain ⟨s,ds⟩ := rot.1.left d
  have ns : ¬ Origin Q s := fun h => nd ((rot.1.origin ds).mpr h)
  have jl := hs_turn_same rot.1 ds ij kl ((m.toParallel.compare nd xi yk).mp xy)
  exact hs_turn_same rot.1.flip ds zw uv ((n.toParallel.compare ns jw lv).mp jl)

/-- When the two displacements are conjugate, the combined change
    takes the blank to a point on the common silent line. -/
theorem early_conj_origin (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (fp : N f p) (pd : R p d) (ea : Aligned Q e a) (ab : RawRead Q e a e b)
    (m : Slide Q f M) (g : Slide Q f G) (oa : M o a) (ob : G o b) :
    ∃ z w, R z w ∧ Same Q d z o ∧ ∃ i j, M o i ∧ R i j ∧ G j w := by
  obtain ⟨r,or'⟩ := rot.1.left o
  have zr := (rot.1.origin or').mp zero
  have er : Same Q e o r := fun t _ =>
    ⟨fun h => (zero t h).elim,fun h => (zr t h).elim⟩
  obtain ⟨z,w,zw,az,bw,move⟩ :=
    early_conj_shift sym loop rot fe run cover m g or' (fun _ _ => Iff.rfl) er oa ob
  obtain ⟨c,x,y,ac,xy,ax,cy,quiet⟩ := early_conj_point sym loop zero rot fe slide oe run fp pd ea
  have cb := raw_unique sym loop run ac ab
  have wy : Same Q e w y := fun t et => (bw t et).symm.trans ((cb t).symm.trans (cy t et))
  have zx := both z x ((frame_directional sym).mpr (fun t et => (az t et).symm.trans (ax t et)))
    ((frame_directional sym).mpr (hs_turn_same rot.1.flip fe zw xy wy))
  exact ⟨z,w,zw,fun t dt => (zx t).trans (quiet t dt),move⟩

end

/-! ## RHEarlyConjAdd -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b c d i j k l m p q r s t u v w x y z : X}
variable {g h : X}
variable {G R N : X → X → Prop}

/-- Additive compatibility of the recovered adjoint. The two
    slides can be arbitrary witnesses of their sums. The proof
    uses comparisons at the transverse corner and its perpendicular. -/
theorem early_conj_add (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ex : Aligned Q e x) (ab : RawRead Q e a e b) (xy : RawRead Q e x e y)
    (sum : AxisSum Q f o a x u) (other : AxisSum Q f o b y v) :
    RawRead Q e u e v := by
  have ea := axis_sum_axis zero cover sum
  have eu := axis_sum_closed sym loop zero rot fe run cover sum ex
  have ev := axis_sum_closed sym loop zero rot fe run cover other (frame_direction.mp xy.1)
  obtain ⟨M,m,oa,xu⟩ := sum
  obtain ⟨G,g,ob,yv⟩ := other
  obtain ⟨p,fp⟩ := slide.toParallel.total f
  obtain ⟨d,pd⟩ := rot.1.left p
  have ne : ¬ Origin Q e := fun z => z e loop
  have of' : Same Q e o f := fun t et =>
    ⟨fun q => (zero t q).elim,fun q => (hs_perp_line rot fe (rw_align et) q).elim⟩
  have pe := ((slide.toParallel.compare ne oe fp).mp of' e (.inl rfl)).mp loop
  have nd : ¬ Origin Q d := fun z => (rot.1.origin pd).mpr z e pe
  obtain ⟨l,k,lk,lo,ol⟩ := early_conj_origin sym loop zero rot fe slide oe run cover both
    fp pd ea ab m g oa ob
  obtain ⟨b',i,j,xb,ij,xi,bj,io⟩ := early_conj_point sym loop zero rot fe slide oe run fp pd ex
  have yb := raw_unique sym loop run xy xb
  obtain ⟨z,w,zw,uz,vw,iz⟩ := early_conj_shift sym loop rot fe run cover m g ij xi
    (fun t et => (yb t).trans (bj t et)) xu yv
  have zl := early_conj_parallel rot m g nd zw lk iz ol io
  obtain ⟨c,r,s,uc,rs,ur,cs,ro⟩ := early_conj_point sym loop zero rot fe slide oe run fp pd eu
  have dr : Same Q d z r := fun t dt => (zl t dt).trans ((lo t dt).trans (ro t dt).symm)
  obtain ⟨_,_,h,ou,_⟩ := axis_sum_total sym loop zero run slide oe eu o
  have zr := early_two_reads sym loop zero rot fe run cover h ou uz ur pd (sym _ _ pe) dr
  have ws : Same Q e w s := hs_turn_same rot.1 fe zw rs (fun t _ => zr t)
  have cv : Same Q e c v := fun t et => (cs t et).trans ((ws t et).symm.trans (vw t et).symm)
  exact early_rename sym loop run uc
    (early_conj_line sym loop run loop (frame_direction.mp uc.1) ev cv)

end

/-! ## RHLocalFibre -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i j k p r s t u v x y z : X}
variable {h : X}
variable {H G A R : X → X → Prop}

/-- Reproduction of contact as the unit reading in reverse order forces
    symmetry and calibrates the unit. The converse uses total return. -/
theorem local_unit (whole : WholeReading Q e) :
    (∀ x y, Q x y ↔ RawRead Q e y x e) ↔
      (∀ x y, Q x y → Q y x) ∧ Q e e := by
  constructor
  · intro same
    obtain ⟨_,_,_,_,eq⟩ := whole e e
    have w := (eq e).mp ⟨.inl (fun _ => Iff.rfl),raw_self⟩
    have loop : Q e e := by
      apply (same e e).mpr
      refine ⟨w.1,raw_self,?_⟩
      rcases w.2.2 with z|⟨H,G,i,p,vi,iu⟩
      · exact .inl z
      obtain ⟨j,ej⟩ := p.1.1 e
      exact .inr ⟨H,G,j,p,ej,(w.2.1 H G p i j vi ej).mp iu⟩
    exact ⟨fun x y h => (((same x y).mp h).2.1 Eq Eq
      (repeat_paired.mpr (sc_refl Q)) y e rfl rfl).mpr loop,loop⟩
  rintro ⟨sym,loop⟩ x y
  exact (Iff.intro (sym x y) (sym y x)).trans (raw_contact sym loop whole y x)

/-- Only one fibre of (5) is tested. The mark has a blank transverse
    reading. Every point with that reading should belong to (4) at e. -/
theorem local_cover (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (fibre : ∀ x, Contact.Agree Q f x e → Contact.A Q e x) (x : X) :
    (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x := by
  have run := ((raw_whole sym loop).mp whole).1
  have read : ∀ y, ∃ a, Aligned Q e a ∧ Same Q e y a := fun y =>
    (raw_projection sym loop whole y).imp
      (fun _ h => ⟨frame_direction.mp h.1,(frame_directional sym).mp h.2⟩)
  obtain ⟨y,xy⟩ := rot.1.left x
  obtain ⟨a,ea,ya⟩ := read y
  rcases contact_reach sym loop run ea with blank|⟨H,G,p,h⟩
  · have fx := rr_quiet rot.1.flip fe xy (show sx_quiet Q e y from
      fun t et yt => blank t ((ya t et).mp yt))
    exact .inr (frame_direction.mp (fibre x ((frame_directional sym).mpr (fun t ft =>
      ⟨fun h => (fx t ft h).elim,fun h => (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ h)).elim⟩))))
  obtain ⟨u,eu⟩ := p.2.1.1 e
  have along := (p.2.1.2.2 eu e).mp am_unit
  have yu := ((rw_same sym).mpr ya u (rw_line.mpr along)).mpr ((p.2.2 h eu).mp loop)
  obtain ⟨t,tu⟩ := rot.1.right u
  exact .inl (rw_hit sym (rw_line.mpr ((ir_aligned rot.1 fe tu).mpr along))
    ((rot.1.edge xy tu).mpr yu))

/-- Any direction meeting the first axis has all its readings
    represented there. Move one contact to the reference first. -/
theorem local_proxy (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (et : Radial Q e t) (kt : Q k t) (x : X) :
    ∃ a, Aligned Q e a ∧ Same Q k x a := by
  obtain ⟨run,read⟩ := (raw_whole sym loop).mp whole
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align et)).resolve_left
    (fun z => z k (sym _ _ kt))
  obtain ⟨u,uk⟩ := p.2.1.2.1 k
  have ue := (p.2.2 h uk).mpr (sym _ _ kt)
  obtain ⟨a,r⟩ := read u x
  have s := (early_contact_read sym loop zero rot fe whole cover (sym _ _ ue) r.1).mp r
  exact ⟨a,frame_direction.mp r.1,rsl_read sym (sc_swap sym p) uk s⟩

/-- The representatives of every live test can be found on one
    of the two axes. No joint separation is used. -/
theorem local_represent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (live : ¬ Origin Q k) (x : X) :
    ∃ a, (Aligned Q e a ∨ Aligned Q f a) ∧ Same Q k x a := by
  rcases cover k with ⟨t,ft,kt⟩|ek
  · obtain ⟨u,ku⟩ := rot.1.left k
    obtain ⟨v,xv⟩ := rot.1.left x
    obtain ⟨w,tw,_,ew⟩ := rot.1.ray fe ft
    obtain ⟨b,eb,vb⟩ := local_proxy sym loop zero rot fe whole cover ew
      ((rot.1.edge ku tw).mp kt) v
    obtain ⟨a,ab⟩ := rot.1.right b
    exact ⟨a,.inr ((ir_aligned rot.1 fe ab).mpr eb),hs_turn_same rot.1.flip ku xv ab vb⟩
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run ek).resolve_left live
  obtain ⟨a,ea,xa⟩ := raw_projection sym loop whole x
  exact ⟨a,.inl (frame_direction.mp ea),rsl_read sym p h ((frame_directional sym).mp xa)⟩

end

/-! ## RHLocalPinAxis -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f a b k p t u x y z : X}
variable {h : X}

/-- Normalize a positive axial reading that is silent in the transverse
    direction. Only the one fibre at the contact of e is tested. -/
theorem pin_split (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e)
    (pin : ∀ x, Q x e → sx_quiet Q f x → SameRow Q x e)
    (miss : sx_quiet Q f x) :
    Aligned Q e x ∨ sx_quiet Q e x := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨a,ea,xa⟩ := raw_projection sym loop whole x
  rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
  · exact .inr (fun t et xt => z t ((xa t (frame_direction.mpr (rw_align et))).mp xt))
  obtain ⟨b,k⟩ := p.2.1.1 e
  have eb := (p.2.1.2.2 k e).mp am_unit
  have xb := (xa b (frame_direction.mpr eb)).mpr ((p.2.2 h k).mp loop)
  obtain ⟨u,ux⟩ := p.1.2.1 x
  have ue := (p.2.2 ux k).mpr xb
  have row := pin u ue (oc_quiet sym (rb_shift_back p) ux miss)
  exact .inl ((p.1.2.2 ux e).mp (am_along am_unit (am_rev row)))

end

/-! ## RHLocalRigid -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b m n p q t u v x y z : X}
variable {h : X}
variable {R : X → X → Prop}

/-- The quiet fibre transports to the other axis. A forward change
    fixing the blank fixes that entire axis by a single reading there. -/
theorem local_other_fixed (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oo : M o o)
    (fx : Aligned Q f x) (xy : M x y) : SameRow Q x y := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨u,ux⟩ := rot.1.right x
  obtain ⟨v,vy⟩ := rot.1.right y
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  have eu := (p.1.2.2 h u).mpr (total_aligned_flip ((ir_aligned rot.1 nf ux).mpr fx))
  have live : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym live (fun t et => hs_perp_line rot fe (rw_align et))
  have fu := hs_axis_quiet sym rot fe zero (hs_closure_axes zero sym (repeat_closure sym loop run))
    off (total_aligned_flip eu)
  have ex := rr_quiet rot.1 fe ux fu
  have yo := m.2.1 (show ¬ Origin Q e from fun z => z e loop) xy oo
    (fun t et => ⟨fun q => (ex t et q).elim,fun q => (zero t q).elim⟩)
  have fv := rr_quiet rot.1.flip fe vy (fun t et yt => zero t ((yo t et).mp yt))
  have ev := (cover v).resolve_left (fun ⟨t,ft,vt⟩ => fv t ft vt)
  have nv := hs_turn_same rot.1.flip nf ux vy (m.2.2 xy)
  exact (ir_push_row rot.1 ux vy).mp (early_conj_line sym loop run loop
    (total_aligned_flip eu) ev (rsl_read sym (rb_shift_back p) h nv))

/-- The fixed transverse mark detects any movement along the
    first axis without assuming separation. -/
theorem local_axis_fixed (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oo : M o o)
    (ex : Aligned Q e x) (live : ¬ Origin Q x) (xy : M x y) : SameRow Q x y := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨v,fv⟩ := m.1 f
  have row := local_other_fixed sym loop zero rot fe whole cover m oo am_unit fv
  obtain ⟨_,_,p,px⟩ := (contact_reach sym loop run ex).resolve_left live
  have fx : sx_quiet Q f x := oc_quiet sym p px (fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))
  have ey := (cover y).resolve_left
    (fun ⟨t,ft,yt⟩ => fx t ft ((m.2.2 xy t ft).mpr yt))
  have ax := total_aligned_flip ((p.1.2.2 px y).mp (total_aligned_flip ey))
  rcases rw_line.mpr ax with same|apart
  · exact same
  have along : Aligned Q f x := by
    apply rw_align
    right
    rintro ⟨t,ft,xt⟩
    have nt : ¬ Origin Q t := fun z => z x (sym _ _ xt)
    have test := m.2.1 nt fv xy (rb_shift_meet sym ft xt)
    exact apart ⟨t,xt,(test t (.inl rfl)).mp ((row t).mp ft)⟩
  exact (rot.2 f e fe e (total_aligned_flip ((p.1.2.2 px f).mpr along)) loop).elim

/-- For a live direction, compare a point to a representative on
    a fixed axis. This suffices even for a change acting only forward. -/
theorem local_rigid (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oo : M o o) (xy : M x y) : SameRow Q x y := by
  have run := ((raw_whole sym loop).mp whole).1
  intro t
  have test (nt : ¬ Origin Q t) : Q x t ↔ Q y t := by
    obtain ⟨a,ax,xa⟩ := local_represent sym loop zero rot fe whole cover nt x
    obtain ⟨b,ab⟩ := m.1 a
    have fixed : Q a t ↔ Q b t := by
      rcases ax with ea|fa
      · rcases contact_reach sym loop run ea with blank|⟨_,_,p,h⟩
        · have bo := m.2.1 nt ab oo (fun u _ =>
            ⟨fun q => (blank u q).elim,fun q => (zero u q).elim⟩)
          exact (Iff.intro (fun q => (blank t q).elim) (fun q => (zero t q).elim)).trans
            (bo t (.inl rfl)).symm
        have live : ¬ Origin Q a := fun z => (sc_origin p h).mpr z e loop
        exact local_axis_fixed sym loop zero rot fe whole cover m oo ea live ab t
      exact local_other_fixed sym loop zero rot fe whole cover m oo fa ab t
    exact (xa t (.inl rfl)).trans (fixed.trans ((m.2.1 nt xy ab xa) t (.inl rfl)).symm)
  exact ⟨fun q => (test (fun z => z x (sym _ _ q))).mp q,
    fun q => (test (fun z => z y (sym _ _ q))).mpr q⟩

end

/-! ## RHLocalSeparation -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b c i j k l m n p q r s t u v x y z : X}
variable {h : X}
variable {H A R N : X → X → Prop}

/-- Conjugate the shift to move to its predecessor. The composite
    fixes the blank, so rigidity proves reversibility before separation. -/
theorem local_slide (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oe : M o e) :
    Slide Q f (fun x y => ∃ z, M x z ∧ SameRow Q z y) := by
  have run := ((raw_whole sym loop).mp whole).1
  let A := fun x y => ∃ z, M x z ∧ SameRow Q z y
  have p : ContactForward Q f A := contact_saturate m
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,pair,h⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨H,q,sat⟩ := ge_saturate pair
  obtain ⟨r,orr⟩ := pair.1.1 o
  have zr := (sc_origin pair orr).mp zero
  have oo := sat o r o orr (fun t => ⟨fun h => (zr t h).elim,fun h => (zero t h).elim⟩)
  let N := fun x y => ∃ a b, H a x ∧ A a b ∧ H b y
  obtain ⟨b,surj⟩ := contact_conjugate sym p q
  have on' : N o n := ⟨o,e,oo,⟨e,oe,am_refl⟩,sat _ _ _ h am_refl⟩
  obtain ⟨z,nz⟩ := m.1 n
  have blank := contact_predecessor sym loop zero rot fe run cover nf m oe nz
  have no : A n o := ⟨z,nz,fun t =>
    ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩⟩
  have id {x y z} (xy : N x y) (yz : A y z) : SameRow Q x z := by
    refine local_rigid (M:=Chain N A) sym loop zero rot fe whole cover
      ⟨?_,?_,?_⟩ ⟨n,on',no⟩ ⟨y,xy,yz⟩
    · intro u
      obtain ⟨v,uv⟩ := b.1 u
      obtain ⟨w,vw⟩ := p.1 v
      exact ⟨w,v,uv,vw⟩
    · rintro _ _ _ _ _ nk ⟨_,l,q⟩ ⟨_,r,s⟩ same
      exact p.2.1 nk q s (b.2.1 nk l r same)
    rintro a c ⟨_,l,q⟩ t ft
    exact (b.2.2 l t ft).trans (p.2.2 q t ft)
  have onto : ∀ y, ∃ x, A x y := by
    intro y
    obtain ⟨x,yx⟩ := b.1 y
    obtain ⟨u,xu⟩ := m.1 x
    exact ⟨x,u,xu,am_rev (id yx ⟨u,xu,am_refl⟩)⟩
  refine ⟨⟨p.1,onto,?_⟩,p.2.2⟩
  intro k x y u v nk xu yv
  refine ⟨p.2.1 nk xu yv,?_⟩
  intro same
  obtain ⟨i,ix⟩ := surj onto x
  obtain ⟨j,jy⟩ := surj onto y
  exact b.2.1 nk ix jy (fun t kt =>
    (id ix xu t).trans ((same t kt).trans (id jy yv t).symm))

/-- A single fibre determines joint separation. Translate the
    common transverse reading to the blank and separate there. -/
theorem local_separate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (fibre : ∀ x, Contact.Agree Q f x e → Contact.A Q e x)
    (zero : Origin Q o) (m : ContactForward Q f M) (oe : M o e) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  have run := ((raw_whole sym loop).mp whole).1
  have cover := local_cover sym loop whole rot fe fibre
  have slide := local_slide sym loop zero rot fe whole cover m oe
  intro x y a b
  exact early_separate_f sym loop zero rot fe run cover slide ⟨e,oe,am_refl⟩ loop
    ((frame_directional sym).mp b) ((frame_directional sym).mp a)

/-- With separation the blank transverse fibre is exactly the
    direction of the unit, including all names of each row. -/
theorem local_polar (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (x : X) : Contact.Agree Q f x e ↔ Contact.A Q e x := by
  have run := ((raw_whole sym loop).mp whole).1
  have quiet (a : X) (ea : Contact.A Q e a) : Contact.Agree Q f a e := by
    have base : sx_quiet Q f e := fun t ft et =>
      rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et)
    have miss : sx_quiet Q f a := by
      rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
      · exact fun t _ => z t
      exact oc_quiet sym p h base
    exact (frame_directional sym).mpr (fun t ft =>
      ⟨fun q => (miss t ft q).elim,fun q => (base t ft q).elim⟩)
  refine ⟨?_,quiet x⟩
  intro s
  obtain ⟨a,ea,xa⟩ := raw_projection sym loop whole x
  have ax := both a x (fun t et => (xa t et).symm)
    (fun t ft => (quiet a ea t ft).trans (s t ft).symm)
  exact frame_direction.mpr (am_along (frame_direction.mp ea) ax)

end

/-! ## RHRepeatSupply -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a i j k p q t u v x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {H G R N : X → X → Prop}

/-- Reproduce a live comparison by a cell in the reference row.
    The inverse motion explicitly detects the reversed reading. -/
theorem repeat_supply (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (comm : hs_pair_order Q)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G u, sc_pair Q H G ∧ H e u ∧ H u a) :
    Contact.Reproduce Q e := by
  intro a ea
  rcases roots a (frame_direction.mp ea) with z|⟨H,G,u,p,eu,ua⟩
  · exact .inl z
  obtain ⟨v,ve⟩ := p.2.1.2.1 e
  have ru := (p.1.2.2 eu e).mp am_unit
  have rv := (p.2.1.2.2 ve e).mpr am_unit
  have first : Contact.Match Q e u e u := fun _ _ q _ _ h j =>
    sc_row (repeat_paired.mp q) h j u
  exact .inr ⟨e,u,u,v,frame_direction.mpr ru,frame_direction.mpr rv,
    first,repeat_opposite comm p eu ve,repeat_read sym comm p ve ua,
    _,_,e,repeat_paired.mpr (rb_shift_back p),eu,loop⟩

/-- In the presence of a perpendicular motion and a slide, crossing
    closure recovers the return law. Its converse uses neither. -/
theorem repeat_iff (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e) :
    Contact.Reproduce Q e ↔ hs_axis_closure Q e := by
  refine ⟨repeat_closure sym loop,?_⟩
  intro closed
  have ne : ¬ Origin Q e := fun z => z e loop
  have nf : ¬ Origin Q f := fun z => ne ((rot.1.origin fe).mp z)
  have quiet : sx_quiet Q e f := fun t et => hs_perp_line rot fe (rw_align et)
  have off := ge_off sym nf quiet
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a :=
    fun al => hs_closure_axes zero sym closed al
  have comm : hs_pair_order Q :=
    fun p q h i j k => hs_pencil_commute sym rot fe zero slide oe axes off p q h i j k
  exact repeat_supply sym loop comm (hs_closure_roots sym rot fe zero slide oe off ne closed)

/-- On the face where the unit contacts itself the only remaining
    condition here is the separately displayed geometric base. -/
theorem repeat_support (loop : Q e e) :
    (∃ K L, rax_solution Q e K L) ↔
    Contact.Reproduce Q e ∧ ∃ o f R N, hs_frame_base Q e o f R N := by
  apply Iff.trans hs_frame_support.symm
  constructor
  · rintro ⟨o,f,R,N,base,closed⟩
    have copy := base
    obtain ⟨sym,z,_,rot,fe,slide,oe,_⟩ := copy
    exact ⟨(repeat_iff sym loop rot fe z slide oe).mpr closed,o,f,R,N,base⟩
  rintro ⟨run,o,f,R,N,base⟩
  exact ⟨o,f,R,N,base,repeat_closure base.1 loop run⟩

end

/-! ## RHRepeatUnique -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e v x y z : X}
variable {H G A : X → X → Prop}

/-- A change fixing e fixes every point obtained from e by a line
    motion. If it moved such a point, every direction would contain e. -/
theorem repeat_fixed (sym : ∀ x y, Q x y → Q y x)
    (off : ¬ ∀ y, Contact.A Q e y) (move : pmv_pair Q H G)
    (ee : H e e) (xz : H x z) (leg : LineMotion Q A) (ex : A e x) :
    SameRow Q x z := by
  rcases pmv_spread sym move xz with same|sep
  · exact same
  apply False.elim
  apply off
  intro y
  obtain ⟨v,yv⟩ := move.1.1 y
  apply frame_direction.mpr
  rcases pmv_spread sym move yv with fixed|other
  · exact total_aligned_flip ((leg.2.2 ex y).mpr (rw_align (sep y v yv fixed)))
  exact rw_align (other e e ee am_refl)

end

/-! ## RHContactMotion -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e a b d i k p q r t u v x y z : X}
variable {h : X}
variable {H G A B U V : X → X → Prop}

/-- Change the two inputs separately. Corresponding preimages of
    the same output must agree on direction membership. -/
def ContactTransport (Q U V : X → X → Prop) :=
  (∀ x, ∃ u, U x u) ∧ (∀ u, ∃ x, U x u) ∧
  (∀ x, ∃ u, V x u) ∧ (∀ u, ∃ x, V x u) ∧
  (∀ {x y u v}, U x u → V y v → (Q x y ↔ Q u v)) ∧
  ∀ {x y u}, U x u → V y u → ∀ k, Contact.A Q k x ↔ Contact.A Q k y

theorem contact_transport (d : Bridge Q Q U) :
    ContactTransport Q U U := by
  refine ⟨d.left,d.right,d.left,d.right,d.edge,?_⟩
  intro x y u xu yu k
  obtain ⟨t,kt⟩ := d.left k
  exact frame_direction.trans ((ir_aligned d kt xu).trans
    ((ir_aligned d kt yu).symm.trans frame_direction.symm))

/-- Compare the two ways of returning from a common output. -/
theorem contact_cross (sym : ∀ x y, Q x y → Q y x) (tr : ContactTransport Q U V) :
    sc_pair Q (fun x y => ∃ u, U x u ∧ V y u) (fun x y => ∃ u, V x u ∧ U y u) := by
  obtain ⟨ul,ur,vl,vr,edge,dir⟩ := tr
  apply repeat_paired.mp
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨u,xu⟩ := ul x
    obtain ⟨y,yu⟩ := vr u
    exact ⟨y,u,xu,yu⟩
  · intro y
    obtain ⟨u,yu⟩ := vl y
    obtain ⟨x,xu⟩ := ur u
    exact ⟨x,u,xu,yu⟩
  · rintro x y ⟨u,xu,yu⟩ k
    exact dir xu yu k
  · intro x
    obtain ⟨u,xu⟩ := vl x
    obtain ⟨y,yu⟩ := ur u
    exact ⟨y,u,xu,yu⟩
  · intro y
    obtain ⟨u,yu⟩ := ul y
    obtain ⟨x,xu⟩ := vr u
    exact ⟨x,u,xu,yu⟩
  · rintro x y ⟨u,xu,yu⟩ k
    exact (dir yu xu k).symm
  rintro x y z t ⟨u,xu,zu⟩ ⟨v,yv,tv⟩
  exact (edge xu yv).trans
    ((Iff.intro (sym u v) (sym v u)).trans
      ((edge tv zu).symm.trans (Iff.intro (sym t z) (sym z t))))

/-- One fixed row forces the whole first motion to fix every row.
    The blank case is handled at the point where it occurs. -/
theorem contact_fixed (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ y, Contact.A Q e y) (run : Contact.Reproduce Q e)
    (p : sc_pair Q H G) (eb : H e b) (be : SameRow Q b e) (yz : H y z) :
    SameRow Q y z := by
  obtain ⟨A,q,sat⟩ := ge_saturate p
  have ee := sat _ _ _ eb be
  have az := sat _ _ _ yz am_refl
  rcases pmv_spread sym (pmv_of q) az with row|sep
  · exact row
  rcases repeat_roots sym loop run y (rw_align (sep e e ee am_refl)) with blank|⟨B,C,u,r,eu,uy⟩
  · have zero := (sc_origin p yz).mp blank
    exact fun t => ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩
  exact repeat_fixed sym off (pmv_of q) ee az (sc_join r r).1 ⟨u,eu,uy⟩

/-- A contact at the unit survives using the first transport in
    both slots. This fixes the discrepancy at the unit, hence everywhere. -/
theorem contact_agree (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ y, Contact.A Q e y) (run : Contact.Reproduce Q e)
    (tr : ContactTransport Q U V) (xe : Q x e) (xa : U x a) (ei : U e i) (ai : Q a i)
    (yu : U y u) (zu : V z u) : SameRow Q y z := by
  obtain ⟨b,bi⟩ := tr.2.2.2.1 i
  have p := contact_cross sym tr
  have xb := (tr.2.2.2.2.1 xa bi).mpr ai
  have be := ge_touch (total_aligned_flip ((p.1.2.2 ⟨i,ei,bi⟩ e).mp am_unit))
    (sym x b xb) (sym x e xe)
  exact contact_fixed sym loop off run p ⟨i,ei,bi⟩ be ⟨u,yu,zu⟩

/-- All contacts are now preserved and reflected with one transport. -/
theorem contact_bridge (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ y, Contact.A Q e y) (run : Contact.Reproduce Q e)
    (tr : ContactTransport Q U V) (xe : Q x e) (xa : U x a) (ei : U e i) (ai : Q a i) :
    Bridge Q Q U := by
  refine ⟨tr.1,tr.2.1,?_⟩
  intro p q u v pu qv
  obtain ⟨z,zv⟩ := tr.2.2.2.1 v
  have qz := contact_agree sym loop off run tr xe xa ei ai qv zv
  exact (rw_column sym qz).trans (tr.2.2.2.2.1 pu zv)

/-- For the perpendicular transport, self-contact of one image suffices. -/
theorem contact_perp (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ y, Contact.A Q e y) (run : Contact.Reproduce Q e)
    (tr : ContactTransport Q U V) (ei : U e i) (ii : Q i i)
    (quiet : ∀ x u, U x u → ∀ y, Contact.A Q y x → ¬ Q y u) :
    hs_perp_motion Q U :=
  ⟨contact_bridge sym loop off run tr loop ei ei ii,
    fun x u xu y yx => quiet x u xu y (frame_direction.mpr yx)⟩

end

/-! ## RHContactOutput -/
section
open Concise.NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f a i t x y : X}
variable {A U V R : X → X → Prop}

/-- The target of a local change only has to be silent on the other
    reading. The change need carry just the displayed contact in
    common order. The remaining contacts and the target axis follow. -/
theorem contact_place (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (place : ∀ x, Q x e → ∃ U V a i, ContactTransport Q U V ∧
      U x a ∧ U e i ∧ Q a i ∧ ∀ t, Contact.A Q f t → ¬ Q a t) :
    ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  intro x xe
  obtain ⟨U,V,a,i,tr,xa,ei,ai,quiet⟩ := place x xe
  have off : ¬ ∀ y, Contact.A Q e y := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  exact ⟨a,U,contact_bridge sym loop off run tr xe xa ei ai,xa,(cover a).resolve_left
    (fun ⟨t,ft,at'⟩ => quiet t (frame_direction.mpr (rw_align ft)) at')⟩

end

/-! ## RHContactSeed -/
section
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a i j m p t u v x y z : X}
variable {h : X}
variable {A U V R S N : X → X → Prop}

/-- Every reading at the mark has a representative along it.
    The transverse reading therefore supplies the blank. -/
theorem contact_empty (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (read : ∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a) :
    ∃ o, Origin Q o := by
  obtain ⟨o,eo,fo⟩ := read f
  refine ⟨o,?_⟩
  rcases contact_reach sym loop run (frame_direction.mp eo) with blank|⟨_,_,p,h⟩
  · exact blank
  obtain ⟨v,ev⟩ := p.2.1.1 e
  have along := (p.2.1.2.2 ev e).mp am_unit
  have ov := (p.2.2 h ev).mp loop
  exact (hs_perp_line rot fe along ((fo v (frame_direction.mpr along)).mpr ov)).elim

/-- A single hit after changing the transverse mark determines
    where the blank goes. No particular name of the blank is fixed. -/
theorem contact_land (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e) (ou : M o u) :
    SameRow Q u e := by
  have ne : ¬ Origin Q e := fun z => z e loop
  have fo : Same Q e f o := fun t et =>
    ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
  have ue := (m.2.1 ne fy ou fo e (.inl rfl)).mp ye
  exact contact_equal sym loop rot fe both
    (fun t ft ut => zero t ((m.2.2 ou t ft).mpr ut)) ue

/-- Precisely the tests used on contacts before reconstructing a
    solution. This definition mentions no sum, multiplication,
    evaluator, table, slide, inverse, turn period or exponent. -/
def DirectionTests (Q : X → X → Prop) (e : X) :=
  (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Contact.Reproduce Q e ∧
  (∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a) ∧
  ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
    (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
    (∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) ∧
    ∀ x, Q x e → ∃ U V a i, ContactTransport Q U V ∧
      U x a ∧ U e i ∧ Q a i ∧ ∀ t, Contact.A Q f t → ¬ Q a t

theorem contact_frame (h : DirectionTests Q e) :
    ∃ o f R N, hs_frame_input Q e o f R N := by
  obtain ⟨sym,loop,run,read,_,_,f,_,tr,fe,ej,jj,quiet,both,⟨_,_,m,fy,ye⟩,place⟩ := h
  have off : ¬ ∀ y, Contact.A Q e y := fun all => quiet f e fe e (all f) loop
  have rot := contact_perp sym loop off run tr ej jj quiet
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run read
  have cover := contact_cover sym loop zero rot fe run both
    (fun x => (read x).imp (fun _ h => ⟨frame_direction.mp h.1,(frame_directional sym).mp h.2⟩))
  have turn := contact_place sym loop rot fe run cover place
  obtain ⟨u,ou⟩ := m.1 o
  have row := contact_land sym loop zero rot fe both m fy ye ou
  exact contact_forward_frame sym loop zero rot fe run cover turn
    (contact_saturate m) ⟨u,ou,row⟩

end

/-! ## RHContactDirections -/
section
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a d i j s t u v x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {V R N : X → X → Prop}

/-- The converse needs no predetermined choice of transverse mark.
    Its movement is supplied by the solution itself. -/
theorem contact_directions (s : rax_solution Q e K L) (loop : Q e e) :
    DirectionTests Q e := by
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨f,R,N,⟨_,zero,_,rot,fe,slide,oe,_,turn⟩,_⟩ := hs_frame_supply w
  obtain ⟨j,ej⟩ := rot.1.left e
  have run := ((repeat_support loop).mp ⟨K,L,s⟩).1
  have ne : ¬ Origin Q e := fun z => z e loop
  have nf : ¬ Origin Q f := fun z => ne ((rot.1.origin fe).mp z)
  have off := ge_off w.1 nf (fun t et => hs_perp_line rot fe (rw_align et))
  refine ⟨w.1,loop,run,?_,R,R,f,j,contact_transport rot.1,fe,ej,(rot.1.edge ej ej).mp loop,
    fun _ _ h _ a => rot.2 _ _ h _ (frame_direction.mp a),contact_joint w loop rot fe,?_,?_⟩
  · intro x
    obtain ⟨a,v,_⟩ := ap_total w x e
    have move := (calibration_left w (ap_scalar w v.1)).mpr v
    have ax := (calibration_move w).mp move ne
    exact ⟨a,frame_direction.mpr v.1,
      (frame_directional w.1).mpr (fun t et => (ax t et).symm)⟩
  · obtain ⟨y,fy⟩ := slide.toParallel.total f
    have fo : Same Q e f o := fun t et =>
      ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
    exact ⟨N,y,⟨slide.toParallel.total,
      fun nk xu yv => (slide.toParallel.compare nk xu yv).mp,slide.along⟩,
      fy,((slide.toParallel.compare ne fy oe).mp fo e (.inl rfl)).mpr loop⟩
  intro x xe
  obtain ⟨a,V,d,xa,ea⟩ := turn x xe
  obtain ⟨i,ei⟩ := d.left e
  have quiet := hs_axis_quiet w.1 rot fe zero
    (hs_closure_axes zero w.1 (repeat_closure w.1 loop run)) off ea
  refine ⟨V,V,a,i,contact_transport d,xa,ei,(d.edge xa ei).mp xe,?_⟩
  intro t ft at'
  obtain ⟨u,fu,au⟩ := rw_hit w.1 (rw_line.mpr (frame_direction.mp ft)) at'
  exact quiet u fu au

theorem contact_direction_iff :
    DirectionTests Q e ↔ Q e e ∧ ∃ K L, rax_solution Q e K L := by
  refine ⟨fun h => ⟨h.2.1,hs_frame_support.mp (contact_frame h)⟩,?_⟩
  rintro ⟨loop,_,_,s⟩
  exact contact_directions s loop

end

/-! ## RHContactUnique -/
section
variable {X : Type} {Q M P : X → X → Prop}
variable {e o f : X}
variable {h : X}
variable {R N : X → X → Prop}

/-- Build the chart directly from the restored frame, before
    constructing either cubic table. -/
theorem contact_chart (h : DirectionTests Q e) : rw_at Q e := by
  obtain ⟨o,f,R,N,frame⟩ := contact_frame h
  obtain ⟨M,P,raw⟩ := hs_frame_restore frame
  have edge := ce_literal.mpr ⟨e,o,f,M,ce_iff.mpr ⟨P,raw⟩⟩
  obtain ⟨_,_,_,_,_,_,w⟩ := rw_literal.mp (ce_rows.mp edge)
  obtain ⟨_,zero,level,rot,fe,slide,oe,_⟩ := frame.1
  exact (hs_slide_level w rot fe zero slide oe).mpr level

end

/-! ## RHContactArithmetic -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a p t u x z : X}
variable {h : X}
variable {H G : X → X → Prop}

/-- Multiplication by a scalar is the paired change with the indicated
    first image. Blank input and output give the zero branch. -/
theorem contact_multiply (h : DirectionTests Q e) (zero : Origin Q o) (a x z : X) :
    am_mul Q e o a x z ↔ (Origin Q a ∧ Origin Q z) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x z := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  constructor
  · rintro (⟨ao,zo⟩|⟨H,G,p,ea,xz⟩)
    · exact .inl ⟨fun t h => zero t ((ao t).mp h),fun t h => zero t ((zo t).mp h)⟩
    exact .inr ⟨H,G,repeat_paired.mpr (am_exact w p),ea,xz⟩
  rintro (⟨za,zz⟩|⟨H,G,p,ea,xz⟩)
  · have row {u} (zu : Origin Q u) : SameRow Q u o := fun t =>
      ⟨fun h => (zu t h).elim,fun h => (zero t h).elim⟩
    exact .inl ⟨row za,row zz⟩
  exact am_of (repeat_paired.mp p) ea xz

end

/-! ## RHEarlyAction -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a l p q r t u x y z : X}
variable {h : X}
variable {H G A : X → X → Prop}

/-- The earlier multiplication relation is entirely determined by
    contacts and paired changes, including its values away from the axis. -/
theorem early_action (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y) :
    am_mul Q e o a x z ↔ (Origin Q a ∧ Origin Q z) ∨
      ∃ H G, sc_pair Q H G ∧ H e a ∧ H x z := by
  constructor
  · rintro (⟨ao,zo⟩|⟨_,_,p,ea,xz⟩)
    · exact .inl ⟨fun t h => zero t ((ao t).mp h),fun t h => zero t ((zo t).mp h)⟩
    exact .inr ⟨_,_,early_reflect sym loop run zero off p,ea,xz⟩
  rintro (⟨za,zz⟩|⟨_,_,p,ea,xz⟩)
  · have row {u} (zu : Origin Q u) : SameRow Q u o := fun t =>
      ⟨fun h => (zu t h).elim,fun h => (zero t h).elim⟩
    exact .inl ⟨row za,row zz⟩
  exact am_of p ea xz

/-- A scalar exists at every reference name and acts on every point.
    No slide, perpendicular motion or chart enters the construction. -/
theorem early_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (ea : Contact.A Q e a) (x : X) : ∃ y, am_mul Q e o a x y := by
  rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
  · exact ⟨o,.inl ⟨fun t => ⟨fun u => (z t u).elim,fun u => (zero t u).elim⟩,am_refl⟩⟩
  obtain ⟨y,xy⟩ := p.1.1 x
  exact ⟨y,am_of p h xy⟩

theorem early_single (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (l : am_mul Q e o a x y) (r : am_mul Q e o a x z) : SameRow Q y z := by
  rcases (early_action sym loop run zero off).mp l with ⟨za,zy⟩|⟨_,_,p,ea,xy⟩ <;>
    rcases (early_action sym loop run zero off).mp r with ⟨zb,zz⟩|⟨_,_,q,eb,xz⟩
  · exact fun t => ⟨fun h => (zy t h).elim,fun h => (zz t h).elim⟩
  · exact ((sc_origin q eb).mpr za e loop).elim
  · exact ((sc_origin p ea).mpr zb e loop).elim
  obtain ⟨u,uy⟩ := q.1.2.1 y
  have xu := contact_fixed sym loop off run (sc_join p (rb_shift_back q)) ⟨a,ea,eb⟩ am_refl ⟨y,xy,uy⟩
  exact rw_pair_congr q uy xz (am_rev xu)

theorem early_product_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ax : am_mul Q e o a x z) (ex : Contact.A Q e x) : Contact.A Q e z := by
  rcases (early_action sym loop run zero off).mp ax with ⟨_,zz⟩|⟨_,_,p,_,xz⟩
  · exact .inr (fun ⟨t,_,zt⟩ => zz t zt)
  exact frame_direction.mpr ((p.1.2.2 xz e).mp (frame_direction.mp ex))

end

/-! ## RHEarlyAddChart -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a k m s t u v x y z : X}
variable {h : X}
variable {R : X → X → Prop}

/-- An axial increment of a compatible operation preserves the
    transverse reading. -/
theorem axis_sum_forward (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    {W : X → X → X → Prop} (probe : ProbeSum Q W)
    (ea : Aligned Q e a) : ContactForward Q f (W a) := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have silent := hs_axis_quiet sym rot fe zero
    (fun al => hs_closure_axes zero sym (repeat_closure sym loop run) al) off ea
  have oa : Same Q f o a := fun t ft =>
    ⟨fun h => (zero t h).elim,fun h => (silent t ft h).elim⟩
  exact
    ⟨probe.total a,fun nk h k s => probe.compatible nk (fun _ _ => Iff.rfl) s h k,
      fun {_ _} h => probe.compatible nf oa (fun _ _ => Iff.rfl) (probe.zero zero _).1 h⟩

/-- Any operation preserving all directional comparisons and having
    the blank as identity agrees with the constructed slides. The
    operation itself provides the unit slide. -/
theorem axis_sum_probe (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    {W : X → X → X → Prop} (probe : ProbeSum Q W) (ax : W a x u)
    (ea : Aligned Q e a) : AxisSum Q f o a x u := by
  have fw := axis_sum_forward sym loop zero rot fe run probe ea
  have step := axis_sum_forward sym loop zero rot fe run probe am_unit
  have slide := early_slide sym loop zero rot fe run cover both step (probe.zero zero e).2
  have oe : ∃ z, W e o z ∧ SameRow Q z e := ⟨e,(probe.zero zero e).2,am_refl⟩
  obtain ⟨v,_,m,ma,xv⟩ := axis_sum_total sym loop zero run slide oe ea x
  have uv := early_coincide sym loop zero rot fe run cover both
    fw (probe.zero zero a).2 m ma ax xv
  exact axis_sum_move sym ⟨_,m,ma,xv⟩ am_refl am_refl (am_rev uv)

/-- In a recovered geometry the slide construction gives exactly
    intrinsic addition by an axial value, including on ambient inputs. -/
theorem axis_sum_iff (h : DirectionTests Q e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) :
    AxisSum Q f o a x u ↔ Aligned Q e a ∧ IntrinsicSum Q a x u := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  have probe := (an_group w).reversible.toProbeSum
  have cover := hs_frame_cover w rot fe
  have both := contact_joint w h.2.1 rot fe
  constructor
  · intro ax
    have ea := axis_sum_axis zero cover ax
    obtain ⟨v,av⟩ := probe.total a x
    have vu := axis_sum_single h.1 h.2.1 zero rot fe h.2.2.1 cover both
      (axis_sum_probe h.1 h.2.1 zero rot fe h.2.2.1 cover both probe av ea) ax
    exact ⟨ea,(ag_rows w am_refl am_refl vu).mp av⟩
  rintro ⟨ea,ax⟩
  exact axis_sum_probe h.1 h.2.1 zero rot fe h.2.2.1 cover both probe ax ea

end

/-! ## RHEarlyAddDistribute -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d k m p r s t u v x y z : X}
variable {h : X}
variable {A R T : X → X → Prop}

/-- Every recovered scalar preserves addition along the axis.
    No slide or frame is needed beyond the one witnessing the sum. -/
theorem axis_sum_distrib (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (s : AxisSum Q f o a x u) (ka : am_mul Q e o k a b)
    (kx : am_mul Q e o k x y) (ku : am_mul Q e o k u v) :
    AxisSum Q f o b y v := by
  rcases (early_action sym loop run zero off).mp ka with ⟨zk,_⟩|⟨_,_,p,ek,ab⟩
  · have row {r w} (h : am_mul Q e o k r w) : SameRow Q o w :=
      early_single sym loop run zero off
        ((early_action sym loop run zero off).mpr (.inl ⟨zk,zero⟩)) h
    exact axis_sum_move sym (axis_sum_left o f o) (row ka) (row kx) (row ku)
  obtain ⟨c,xc⟩ := p.1.1 x
  obtain ⟨d,ud⟩ := p.1.1 u
  have cy := early_single sym loop run zero off (am_of p ek xc) kx
  have dv := early_single sym loop run zero off (am_of p ek ud) ku
  exact axis_sum_move sym (axis_sum_pair sym zero p s ab xc ud) am_refl cy dv

/-- Given the displacement and the result, the input always exists.
    This also supplies subtraction of axial values. -/
theorem axis_sum_solve (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (run : Contact.Reproduce Q e) (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) (u : X) : ∃ x, AxisSum Q f o a x u := by
  obtain ⟨_,_,m,oa,_⟩ := axis_sum_total sym loop zero run slide oe ea o
  obtain ⟨x,xu⟩ := m.toParallel.onto u
  exact ⟨x,_,m,oa,xu⟩

theorem axis_sum_subtract (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) (eu : Aligned Q e u) :
    ∃ x, Aligned Q e x ∧ AxisSum Q f o a x u := by
  obtain ⟨x,ax⟩ := axis_sum_solve sym loop zero run slide oe ea u
  obtain ⟨_,_,_,du⟩ := axis_sum_reverse ax
  exact ⟨x,axis_sum_closed sym loop zero rot fe run cover du eu,ax⟩

theorem axis_sum_cancel_left (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ax : AxisSum Q f o a x u) (ay : AxisSum Q f o a y v) (uv : SameRow Q u v) :
    SameRow Q x y := by
  obtain ⟨_,m,oa,xu⟩ := ax
  obtain ⟨z,yz⟩ := m.toParallel.total y
  have vz := axis_sum_single sym loop zero rot fe run cover both ay ⟨_,m,oa,yz⟩
  exact pmx_row sym (pmx_of (parallel_reverse m.toParallel)) xu yz (am_trans uv vz)

end

/-! ## RHEarlyConjNorm -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j m q t u x y z : X}
variable {h : X}
variable {H G A R : X → X → Prop}

/-- If b is the transverse reading of x and d its adjoint, place
    b on the transverse axis. The resulting point has the transverse
    reading of x and reports the product b d against x. -/
theorem early_transverse_value (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (whole : WholeReading Q e)
    (read : RawRead Q e f x b) (bd : am_star Q e o b d) (mul : am_mul Q e o b d u) :
    ∃ w, Same Q e o w ∧ Same Q f x w ∧ RawRead Q e x w u := by
  have run := ((raw_whole sym loop).mp whole).1
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  rcases (early_action sym loop run zero off).mp mul with ⟨zb,zu⟩|⟨H,G,h,eb,du⟩
  · have match0 : Contact.Match Q f o e b := fun _ _ _ i j _ _ =>
      ⟨fun q => (zero i (sym _ _ q)).elim,fun q => (zb j (sym _ _ q)).elim⟩
    refine ⟨o,fun _ _ => Iff.rfl,early_transverse_agree sym loop rot fe run
      (raw_chain read.2.1 (raw_flip match0)),.inr (fun ⟨t,_,ut⟩ => zu t ut),?_,.inl zu⟩
    exact fun _ _ _ i j _ _ =>
      ⟨fun q => (zero i (sym _ _ q)).elim,fun q => (zu j (sym _ _ q)).elim⟩
  obtain ⟨w,fw⟩ := h.1.1 f
  have ff := (rot.1.edge fe fe).mpr loop
  have unit := (raw_contact sym loop whole f f).mp ff
  have inv := rb_shift_back (sc_swap sym h)
  have fw' := raw_second unit.2.1 inv fw eb
  have dx := ((early_star_iff sym loop run zero off).mp bd).2
  have xf := raw_chain (raw_transpose sym read.2.1) dx.2.1
  have eu := early_product_axis sym loop run zero off mul dx.1
  have quiet := oc_quiet sym h fw (fun t et => hs_perp_line rot fe (rw_align et))
  exact ⟨w,fun t et => ⟨fun q => (zero t q).elim,fun q => (quiet t et q).elim⟩,
    early_transverse_agree sym loop rot fe run (raw_chain read.2.1 (raw_flip fw')),
    raw_of_match sym loop run eu (raw_second xf inv fw du)⟩

/-- At every contact of the reference mark, the diagonal is one
    plus the product of the transverse reading with its adjoint.
    The only slide used is the witness for this addition. -/
theorem early_contact_norm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (xe : Q x e) (read : RawRead Q e f x b) (bd : am_star Q e o b d)
    (mul : am_mul Q e o b d u) (sum : AxisSum Q f o e u a) :
    RawRead Q e x x a := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨w,ow,xw,val⟩ := early_transverse_value sym loop zero rot fe whole read bd mul
  have wu := (early_contact_read sym loop zero rot fe whole cover xe val.1).mp val
  have ea := axis_sum_closed sym loop zero rot fe run cover sum (frame_direction.mp val.1)
  obtain ⟨_,m,oe,ua⟩ := sum
  obtain ⟨z,wz⟩ := m.toParallel.total w
  have ez := (m.toParallel.compare (fun q => q e loop) oe wz).mp ow
  have ex := rb_shift_meet sym loop xe
  have xz := both x z ((frame_directional sym).mpr
    (fun t et => (ex t et).symm.trans (ez t et)))
    ((frame_directional sym).mpr (fun t ft => (xw t ft).trans (m.along wz t ft)))
  have za := (m.toParallel.compare (fun q => q e xe) wz ua).mp wu
  exact (early_contact_read sym loop zero rot fe whole cover xe (frame_direction.mpr ea)).mpr
    (fun t xt => (xz t).trans (za t xt))

end

/-! ## RHEarlyConjRealize -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k p q t u v x y : X}
variable {h : X}
variable {H G A R N : X → X → Prop}

/-- Every axial value occurs as the transverse reading of a point
    contacting the reference. -/
theorem early_realize (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (whole : WholeReading Q e)
    (eb : Contact.A Q e b) : ∃ x, Q x e ∧ RawRead Q e f x b := by
  have run := ((raw_whole sym loop).mp whole).1
  have rep : ∃ w, Same Q e o w ∧ Contact.Match Q f w e b := by
    rcases contact_reach sym loop run (frame_direction.mp eb) with zb|⟨H,G,h,k⟩
    · exact ⟨o,fun _ _ => Iff.rfl,fun _ _ _ i j _ _ =>
        ⟨fun q => (zero i (sym _ _ q)).elim,fun q => (zb j (sym _ _ q)).elim⟩⟩
    obtain ⟨w,fw⟩ := h.1.1 f
    have quiet := oc_quiet sym h fw (fun t et => hs_perp_line rot fe (rw_align et))
    have unit := (raw_contact sym loop whole f f).mp ((rot.1.edge fe fe).mpr loop)
    exact ⟨w,fun t et => ⟨fun q => (zero t q).elim,fun q => (quiet t et q).elim⟩,
      raw_second unit.2.1 (rb_shift_back (sc_swap sym h)) fw k⟩
  obtain ⟨w,ow,read⟩ := rep
  obtain ⟨x,wx⟩ := slide.toParallel.total w
  have ex := (slide.toParallel.compare (fun q => q e loop) oe wx).mp ow
  refine ⟨x,(ex e (.inl rfl)).mp loop,raw_of_match sym loop run eb ?_⟩
  intro H G p i j fi ej
  have line := ((repeat_paired.mp p).1.2.2 fi f).mp am_unit
  exact (hs_read_aligned sym (slide.along wx) line).symm.trans (read H G p i j fi ej)

/-- A live diagonal at every contact of e is equivalent to the
    impossibility of cancelling the unit by a scalar times its adjoint. -/
theorem early_no_norm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) :
    (∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) ↔
      ¬ ∃ b d u, am_star Q e o b d ∧ am_mul Q e o b d u ∧ AxisSum Q f o e u o := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  constructor
  · rintro diag ⟨b,d,u,bd,mul,sum⟩
    have eb := ((early_star_iff sym loop run zero off).mp bd).1
    obtain ⟨x,xe,read⟩ := early_realize sym loop zero rot fe slide oe whole eb
    exact diag x o xe (early_contact_norm sym loop zero rot fe whole cover both xe read bd mul sum) zero
  intro no x a xe read za
  obtain ⟨b,fx⟩ := total f x
  obtain ⟨d,star,_,_⟩ := raw_involution sym loop run fx.1
  have bd := (early_star_iff sym loop run zero off).mpr ⟨fx.1,star⟩
  obtain ⟨u,mul⟩ := early_total sym loop run zero fx.1 d
  obtain ⟨v,uv⟩ := slide.toParallel.total u
  have sum : AxisSum Q f o e u v := ⟨_,slide,oe,uv⟩
  have value := early_contact_norm sym loop zero rot fe whole cover both xe fx bd mul sum
  have va := raw_unique sym loop run value read
  have ao : SameRow Q a o := fun t => ⟨fun h => (za t h).elim,fun h => (zero t h).elim⟩
  exact no ⟨b,d,u,bd,mul,axis_sum_move sym sum am_refl am_refl (am_trans va ao)⟩

end

/-! ## RHEarlyIntrinsic -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i j m p q t u v x y z : X}
variable {h : X}
variable {A B R T : X → X → Prop}

/-- The first-coordinate test of every compatible operation is
    forced by the axial slides. -/
theorem early_probe_coordinate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    {W Z : X → X → X → Prop} (p : ProbeSum Q W) (q : ProbeSum Q Z)
    (xy : W x y u) (xy' : Z x y v) : Same Q e u v := by
  obtain ⟨A,a,m,oa,xa⟩ := early_coordinate sym loop zero rot fe run cover slide oe x
  have ea := axis_sum_axis zero cover (show AxisSum Q f o a o a from ⟨A,m,oa,oa⟩)
  obtain ⟨i,ai⟩ := p.total a y
  obtain ⟨j,aj⟩ := q.total a y
  have ij := axis_sum_single sym loop zero rot fe run cover both
    (axis_sum_probe sym loop zero rot fe run cover both p ai ea)
    (axis_sum_probe sym loop zero rot fe run cover both q aj ea)
  have ne : ¬ Origin Q e := fun z => z e loop
  have ui := p.compatible ne xa (fun _ _ => Iff.rfl) xy ai
  have vj := q.compatible ne xa (fun _ _ => Iff.rfl) xy' aj
  exact fun t et => (ui t et).trans ((ij t).trans (vj t et).symm)

/-- Rotating both candidate operations tests the second coordinate
    by the same argument. No placement of arbitrary inputs is used. -/
theorem early_probe_agree (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    {W Z : X → X → X → Prop} (p : ProbeSum Q W) (q : ProbeSum Q Z)
    (xy : W x y u) (xy' : Z x y v) : SameRow Q u v := by
  obtain ⟨a,xa⟩ := rot.1.left x
  obtain ⟨b,yb⟩ := rot.1.left y
  obtain ⟨i,ui⟩ := rot.1.left u
  obtain ⟨j,vj⟩ := rot.1.left v
  have ij := early_probe_coordinate sym loop zero rot fe run cover both slide oe
    (push_probe rot.1 p) (push_probe rot.1 q)
    ⟨x,y,u,xa,yb,ui,xy⟩ ⟨x,y,v,xa,yb,vj,xy'⟩
  exact both u v
    ((frame_directional sym).mpr (early_probe_coordinate sym loop zero rot fe run cover both slide oe p q xy xy'))
    ((frame_directional sym).mpr (hs_turn_same rot.1.flip fe ui vj ij))

/-- The two slides compute precisely the intrinsic point sum.
    Saturation recovers each possible name for an output row. -/
theorem early_intrinsic (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) (x y z : X) :
    IntrinsicSum Q x y z ↔ CrossSum Q e f o x y z := by
  have p := early_probe sym loop zero rot fe run cover both slide oe
  refine ⟨?_,fun h => ⟨_,p,h⟩⟩
  rintro ⟨_,q,h⟩
  obtain ⟨w,xy⟩ := p.total x y
  have wz := early_probe_agree sym loop zero rot fe run cover both slide oe p q xy h
  obtain ⟨A,B,a,b,⟨i,oi,ix⟩,j,yj,jw⟩ := xy
  exact ⟨A,_,a,axis_slide_sat b,⟨i,oi,x,ix,am_refl⟩,j,yj,w,jw,wz⟩

end

/-! ## RHEarlyLaws -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a k r t u v x y z : X}
variable {h : X}
variable {R T : X → X → Prop}

/-- Solvability and cancellation of directional readings for the
    intrinsic operation, before the four-direction condition. -/
theorem early_intrinsic_reversible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) :
    Seed.Reversible Q (IntrinsicSum Q) := by
  have eq := early_intrinsic sym loop zero rot fe run cover both slide oe
  have r := early_reversible sym loop zero rot fe run cover both slide oe
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro x y
    obtain ⟨z,h⟩ := r.toProbeSum.total x y
    exact ⟨z,(eq _ _ _).mpr h⟩
  · intro a za x
    exact ⟨(eq _ _ _).mpr (r.toProbeSum.zero za x).1,(eq _ _ _).mpr (r.toProbeSum.zero za x).2⟩
  · intro k x u y v z w nk xu yv xy uv
    exact r.toProbeSum.compatible nk xu yv ((eq _ _ _).mp xy) ((eq _ _ _).mp uv)
  · intro x z
    obtain ⟨y,h⟩ := r.onto x z
    exact ⟨y,(eq _ _ _).mpr h⟩
  intro k x y z u v nk xy xu
  exact r.back nk ((eq _ _ _).mp xy) ((eq _ _ _).mp xu)

end

/-! ## RHEarlyNormalizePoint -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c i j k p q r t v x y : X}
variable {h : X}
variable {H G A : X → X → Prop}

/-- Normalize a point by undoing the scale whose norm is its
    diagonal reading. The partner change carries the comparison
    at the unit to the one used in the diagonal test. -/
theorem axis_normalize (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (r : RawRead Q e x x a) (nz : ¬ Origin Q a)
    (jk : am_star Q e o j k) (mul : am_mul Q e o j k a) :
    ∃ H G c, sc_pair Q H G ∧ H c x ∧ Q c c := by
  rcases jk with ⟨jo,_⟩|⟨H,G,h,ej,ke⟩
  · have row := early_single sym loop run zero off mul (show am_mul Q e o j k o from .inl ⟨jo,am_refl⟩)
    exact (nz (fun t hit => zero t ((row t).mp hit))).elim
  have p := early_reflect sym loop run zero off h
  obtain ⟨b,kb⟩ := p.1.1 k
  have ba := early_single sym loop run zero off (am_of p ej kb) mul
  obtain ⟨c,cx⟩ := p.1.2.1 x
  obtain ⟨v,cv⟩ := p.2.1.1 c
  have q := sc_join (rb_shift_back p) (sc_swap sym p)
  obtain ⟨i,ei⟩ := q.1.1 e
  have ib := (q.2.2 ei ⟨k,ke,kb⟩).mp loop
  have ia := (rw_column sym ba).mp ib
  have vx := (r.2.1 _ _ (repeat_paired.mpr q) v i ⟨c,cx,cv⟩ ei).mpr ia
  exact ⟨H,G,c,p,cx,(p.2.2 cx cv).mpr (sym _ _ vx)⟩

end

/-! ## RHEarlyPairHit -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i j k p q r s t u v x y z : X}
variable {h : X}
variable {H G R : X → X → Prop}

/-- At a contact of the unit, add the two representatives and
    compare with the sum of the original arguments. Agreement in
    that direction suffices. -/
theorem early_pair_unit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (xe : Q x e) (r : RawRead Q e x y a) (s : RawRead Q e x z b)
    (sum : IntrinsicSum Q y z t) (add : AxisSum Q f o a b u) : RawRead Q e x t u := by
  have run := ((raw_whole sym loop).mp whole).1
  have ya := (early_contact_read sym loop zero rot fe whole cover xe r.1).mp r
  have zb := (early_contact_read sym loop zero rot fe whole cover xe s.1).mp s
  obtain ⟨_,p,yz⟩ := sum
  obtain ⟨v,ab⟩ := p.total a b
  have tv := p.compatible (fun q => q e xe) ya zb yz ab
  have vu := axis_sum_single sym loop zero rot fe run cover both
    (axis_sum_probe sym loop zero rot fe run cover both p ab (frame_direction.mp r.1)) add
  have eu := axis_sum_closed sym loop zero rot fe run cover add (frame_direction.mp s.1)
  exact (early_contact_read sym loop zero rot fe whole cover xe (frame_direction.mpr eu)).mpr
    (fun i xi => (tv i xi).trans (vu i))

/-- Normalize the first slot to a unit contact, add there and
    undo the paired change on the result. -/
theorem early_pair_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (comm : hs_pair_order Q) (h : sc_pair Q H G) (xv : H x v) (ve : Q v e)
    (r : RawRead Q e x y a) (s : RawRead Q e x z b)
    (sum : IntrinsicSum Q y z t) (add : AxisSum Q f o a b u) : RawRead Q e x t u := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨i,ia⟩ := h.2.1.2.1 a
  obtain ⟨j,jb⟩ := h.2.1.2.1 b
  obtain ⟨k,ku⟩ := h.2.1.2.1 u
  have ij := axis_sum_pair sym zero (rb_shift_back (sc_swap sym h)) add ia jb ku
  have first := early_pair_first sym loop run comm h xv ia r
  have second := early_pair_first sym loop run comm h xv jb s
  have read := early_pair_unit sym loop zero rot fe whole cover both ve first second sum ij
  exact early_pair_first sym loop run comm (rb_shift_back h) xv ku read

/-- The reading of a blank first input is blank at every point. -/
theorem early_pair_zero (zero : Origin Q x)
    (r : RawRead Q e x y a) : Origin Q a := by
  rcases r.2.2 with z|⟨_,_,i,p,h,q⟩
  · exact z
  exact ((sc_origin (repeat_paired.mp p) h).mp zero y q).elim

end

/-! ## RHEarlyProduct -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c i j k p q r t u v x y z : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- Multiply by reading the reversed unit comparison and then one
    more cell. The first reading supplies the adjoint of x, which
    cancels the reversal inherent in the second reading. -/
theorem early_product (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ea : Contact.A Q e a) (ex : Contact.A Q e x) (z : X) :
    am_mul Q e o a x z ↔ ∃ u, RawRead Q e x e u ∧ RawRead Q e u a z := by
  obtain ⟨v,xv,vx,_⟩ := raw_involution sym loop run ex
  have step {u t : X} (ux : RawRead Q e u e x) (ax : am_mul Q e o a x t) :
      RawRead Q e u a t := by
    rcases (early_action sym loop run zero off).mp ax with ⟨za,zt⟩|⟨_,_,p,h,k⟩
    · exact ⟨.inr (fun ⟨i,_,g⟩ => zt i g),fun _ _ _ i j _ _ =>
        ⟨fun g => (za i (sym _ _ g)).elim,fun g => (zt j (sym _ _ g)).elim⟩,.inl zt⟩
    have et := frame_direction.mpr ((p.1.2.2 k e).mp (frame_direction.mp ex))
    exact raw_of_match sym loop run et (raw_second ux.2.1 (rb_shift_back (sc_swap sym p)) h k)
  refine ⟨fun ax => ⟨v,xv,step vx ax⟩,?_⟩
  rintro ⟨u,xu,uaz⟩
  have ux := raw_of_match sym loop run ex (raw_flip (raw_transpose sym xu.2.1))
  obtain ⟨t,ax⟩ := early_total sym loop run zero ea x
  have tz := raw_unique sym loop run (step ux ax) uaz
  rcases (early_action sym loop run zero off).mp ax with ⟨za,zt⟩|⟨_,_,p,h,k⟩
  · exact (early_action sym loop run zero off).mpr
      (.inl ⟨za,fun i g => zt i ((tz i).mpr g)⟩)
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact am_of q (sat _ _ _ h am_refl) (sat _ _ _ k tz)

/-- Composition implements multiplication on every input. -/
theorem early_compose (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ab : am_mul Q e o a b c) (bx : am_mul Q e o b x y)
    (ay : am_mul Q e o a y z) : am_mul Q e o c x z := by
  rcases (early_action sym loop run zero off).mp ab with ⟨za,zc⟩|⟨_,_,p,ha,bc⟩
  · rcases (early_action sym loop run zero off).mp ay with ⟨_,zz⟩|⟨_,_,r,ea,_⟩
    · exact (early_action sym loop run zero off).mpr (.inl ⟨zc,zz⟩)
    exact ((sc_origin r ea).mpr za e loop).elim
  obtain ⟨v,yv⟩ := p.1.1 y
  have vz := early_single sym loop run zero off (am_of p ha yv) ay
  rcases (early_action sym loop run zero off).mp bx with ⟨zb,zy⟩|⟨_,_,q,h,k⟩
  · have zv := (sc_origin p yv).mp zy
    exact (early_action sym loop run zero off).mpr
      (.inl ⟨(sc_origin p bc).mp zb,fun i g => zv i ((vz i).mpr g)⟩)
  obtain ⟨_,r,sat⟩ := ge_saturate p
  exact am_of (sc_join q r) ⟨b,h,sat _ _ _ bc am_refl⟩ ⟨y,k,sat _ _ _ yv vz⟩

end

/-! ## RHEarlyTimes -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k m p q r s t u v x y z : X}
variable {g h : X}
variable {H G A B R N : X → X → Prop}

theorem early_mul_move (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ax : am_mul Q e o a x z) (ab : SameRow Q a b) (xy : SameRow Q x y)
    (zu : SameRow Q z u) : am_mul Q e o b y u := by
  rcases (early_action sym loop run zero off).mp ax with ⟨za,zz⟩|⟨_,_,p,h,k⟩
  · exact (early_action sym loop run zero off).mpr
      (.inl ⟨fun t g => za t ((ab t).mpr g),fun t g => zz t ((zu t).mpr g)⟩)
  obtain ⟨v,yv⟩ := p.1.1 y
  have vz := rw_pair_congr p yv k (am_rev xy)
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact am_of q (sat _ _ _ h ab) (sat _ _ _ yv (am_trans vz zu))

/-- Reversal reverses products even before commutation is known. -/
theorem early_star_product (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ax : am_mul Q e o a x z) (ab : am_star Q e o a b)
    (xy : am_star Q e o x y) (zu : am_star Q e o z u) : am_mul Q e o y b u := by
  obtain ⟨ea,ra⟩ := (early_star_iff sym loop run zero off).mp ab
  obtain ⟨ex,rx⟩ := (early_star_iff sym loop run zero off).mp xy
  have rz := ((early_star_iff sym loop run zero off).mp zu).2
  obtain ⟨v,xv,va⟩ := (early_product sym loop run zero off ea ex z).mp ax
  have vy := raw_unique sym loop run xv rx
  have ba := raw_of_match sym loop run ea (raw_flip (raw_transpose sym ra.2.1))
  refine (early_product sym loop run zero off rx.1 ra.1 u).mpr ⟨a,ba,?_⟩
  have m : Contact.Match Q a y a v :=
    fun _ _ p _ _ ai aj => (rw_column sym vy).symm.trans (sc_row (repeat_paired.mp p) ai aj v)
  exact raw_of_match sym loop run rz.1 (raw_chain m (raw_chain (raw_transpose sym va.2.1) rz.2.1))

/-- Commutation follows from the perpendicular symmetry together with
    the reversible change. This does not use a placement or a phase. -/
theorem early_order (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e) (slide : Slide Q f N) (oe : N o e) :
    hs_pair_order Q := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  intro H G A B x a b c d p q xa ab xc cd
  exact hs_pencil_commute sym rot fe zero slide oe
    (fun h => hs_closure_axes zero sym (repeat_closure sym loop run) h) off p q xa ab xc cd

theorem early_mul_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (comm : hs_pair_order Q) (ex : Contact.A Q e x) (ax : am_mul Q e o a x z) :
    am_mul Q e o x a z := by
  obtain ⟨u,xa⟩ := early_total sym loop run zero ex a
  have uz : SameRow Q u z := by
    have blank {i j} (zi : Origin Q i) (zj : Origin Q j) : SameRow Q i j :=
      fun t => ⟨fun h => (zi t h).elim,fun h => (zj t h).elim⟩
    rcases (early_action sym loop run zero off).mp ax with ⟨za,zz⟩|⟨_,_,p,h,k⟩ <;>
      rcases (early_action sym loop run zero off).mp xa with ⟨zx,zu⟩|⟨_,_,q,r,s⟩
    · exact blank zu zz
    · exact blank ((sc_origin q s).mp za) zz
    · exact blank zu ((sc_origin p k).mp zx)
    exact comm p q h s r k
  exact early_mul_move sym loop run zero off xa am_refl am_refl uz

end

/-! ## RHEarlyAddRoots -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i k m p q r t u v x y z : X}
variable {h : X}
variable {A R T : X → X → Prop}

theorem axis_sum_right (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (run : Contact.Reproduce Q e) (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) : AxisSum Q f o a o a := by
  obtain ⟨_,_,m,ma,_⟩ := axis_sum_total sym loop zero run slide oe ea o
  exact ⟨_,m,ma,ma⟩

/-- If two axial values have equal squares, their difference kills
    their sum. Every live difference acts by a reversible motion. -/
theorem axis_two_roots (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) (eb : Aligned Q e b) (aa : am_mul Q e o a a z)
    (bb : am_mul Q e o b b z) : SameRow Q a b ∨ AxisSum Q f o a b o := by
  obtain ⟨d,ed,bd⟩ := axis_sum_subtract sym loop zero rot fe run cover slide oe eb ea
  rcases contact_reach sym loop run ed with blank|⟨_,_,p,h⟩
  · have row : SameRow Q d o := fun t => ⟨fun k => (blank t k).elim,fun k => (zero t k).elim⟩
    exact .inl (axis_sum_single sym loop zero rot fe run cover both
      (axis_sum_move sym bd am_refl row am_refl) (axis_sum_right sym loop zero run slide oe eb))
  right
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  have ae := frame_direction.mpr ea
  have be := frame_direction.mpr eb
  obtain ⟨u,ab⟩ := early_total sym loop run zero ae b
  obtain ⟨v,da⟩ := p.1.1 a
  obtain ⟨w,db⟩ := p.1.1 b
  obtain ⟨t,sum⟩ := axis_sum_total sym loop zero run slide oe eb a
  obtain ⟨r,dt⟩ := p.1.1 t
  have uv := axis_sum_distrib sym loop run zero off bd ab
    (early_mul_comm sym loop run zero off comm ae (am_of p h da)) aa
  have zw := axis_sum_distrib sym loop run zero off bd bb
    (early_mul_comm sym loop run zero off comm be (am_of p h db))
    (early_mul_comm sym loop run zero off comm be ab)
  have wv := axis_sum_pair sym zero p sum db da dt
  have ez := axis_sum_axis zero cover zw
  obtain ⟨q,zr⟩ := axis_sum_total sym loop zero run slide oe ez r
  have qz := axis_sum_assoc sym loop zero rot fe run cover both zw wv zr uv
  have ro := axis_sum_cancel_left sym loop zero rot fe run cover both zr
    (axis_sum_right sym loop zero run slide oe ez) qz
  have zt := (sc_origin p dt).mpr (fun i k => zero i ((ro i).mp k))
  have row : SameRow Q t o := fun i => ⟨fun k => (zt i k).elim,fun k => (zero i k).elim⟩
  exact axis_sum_move sym (axis_sum_comm sym loop zero rot fe run cover both slide oe sum ea)
    am_refl am_refl row

end

/-! ## RHEarlyAddSkew -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q D : X → X → Prop}
variable {e o f a b d i j k n p q r s t u v x y z : X}
variable {g h : X}
variable {H G R T : X → X → Prop}

/-- Subtract the adjoint of a distinguished reading from the reading.
    Its difference is live and its adjoint is its additive inverse. -/
theorem axis_skew_difference (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j) :
    ∃ H G d u, sc_pair Q H G ∧ H e d ∧ G u e ∧ AxisSum Q f o d u o := by
  obtain ⟨_,_,a,b,p,h,k,diff⟩ := phase
  have ea := (p.1.2.2 h e).mp am_unit
  have eb := (p.2.1.2.2 k e).mpr am_unit
  have ab := early_adjoint sym loop run p h k
  have ba := early_adjoint sym loop run (rb_shift_back (sc_swap sym p)) k h
  obtain ⟨d,ed,bd⟩ := axis_sum_subtract sym loop zero rot fe run cover slide oe eb ea
  have live : ¬ Origin Q d := by
    intro zd
    have row : SameRow Q d o := fun t => ⟨fun r => (zd t r).elim,fun r => (zero t r).elim⟩
    exact diff (axis_sum_single sym loop zero rot fe run cover both
      (axis_sum_move sym bd am_refl row am_refl) (axis_sum_right sym loop zero run slide oe eb))
  obtain ⟨H,G,q,hd⟩ := (contact_reach sym loop run ed).resolve_left live
  obtain ⟨u,ue⟩ := q.2.1.2.1 e
  obtain ⟨v,av⟩ := axis_sum_total sym loop zero run slide oe ea u
  have du := early_adjoint sym loop run q hd ue
  have av' := early_conj_add sym loop zero rot fe slide oe run cover both ed ba du bd av
  have vb := raw_unique sym loop run av' ab
  have db := axis_sum_comm sym loop zero rot fe run cover both slide oe bd ed
  obtain ⟨g,dg,_,ga⟩ := axis_sum_reverse db
  have ag := axis_sum_comm sym loop zero rot fe run cover both slide oe ga ea
  have ug := axis_sum_cancel_left sym loop zero rot fe run cover both av ag vb
  exact ⟨H,G,d,u,q,hd,ue,axis_sum_move sym dg am_refl (am_rev ug) am_refl⟩

/-- A crossed square on the live difference is a self-paired motion.
    Its square sends the unit to the negative unit, since applying
    the partner to the cancelling difference sends its adjoint to e. -/
theorem axis_skew_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j) :
    ∃ D i j n, sc_pair Q D D ∧ D e i ∧ D i n ∧ D j e ∧
      AxisSum Q f o e n o ∧ AxisSum Q f o i j o := by
  obtain ⟨H,G,d,u,p,hd,ue,du⟩ := axis_skew_difference sym loop zero rot fe run cover both
    slide oe phase
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have closed := repeat_closure sym loop run
  obtain ⟨_,D,_,q,sq,_⟩ := hs_cross_squares sym (early_order sym loop zero rot fe run slide oe)
    (fun h => hs_closure_axes zero sym closed h) off closed (fun z => z e loop) p
  obtain ⟨i,ei⟩ := q.1.1 e
  obtain ⟨n,step⟩ := q.1.1 i
  obtain ⟨j,je⟩ := q.1.2.1 e
  obtain ⟨b,db⟩ := p.2.1.1 d
  obtain ⟨z,oz⟩ := p.2.1.1 o
  have row {w} (zw : Origin Q w) : SameRow Q w o :=
    fun t => ⟨fun h => (zw t h).elim,fun h => (zero t h).elim⟩
  have g := sc_swap sym p
  have be := axis_sum_pair sym zero g du db ue oz
  have ne := axis_sum_move sym be (am_rev (sq e d b hd db i n ei step))
    am_refl (row ((sc_origin g oz).mp zero))
  have en := axis_sum_comm sym loop zero rot fe run cover both slide oe ne am_unit
  obtain ⟨s,so⟩ := q.1.2.1 o
  have ij := axis_sum_pair sym zero (rb_shift_back q) ne step je so
  exact ⟨D,i,j,n,q,ei,step,je,en,axis_sum_move sym ij am_refl am_refl
    (row ((sc_origin q so).mpr zero))⟩

end

/-! ## RHEarlyAddFixed -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q D : X → X → Prop}
variable {e o f a b c i j m n p t x y : X}
variable {H G A R T : X → X → Prop}

theorem axis_fixed_row (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (aa : RawRead Q e a e a)
    (ab : SameRow Q a b) (bc : RawRead Q e b e c) : SameRow Q a c := by
  have m : Contact.Match Q b e a e :=
    fun _ _ p _ _ bi aj => rw_pair_congr (repeat_paired.mp p) bi aj (am_rev ab) e
  exact raw_unique sym loop run (raw_of_match sym loop run aa.1 (raw_chain m aa.2.1)) bc

/-- Both square roots of minus one are exchanged by reversal.
    If either is fixed, the unit must be its own negative. -/
theorem axis_no_fixed_root (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j)
    (ne : ¬ AxisSum Q f o e e o) (en : AxisSum Q f o e n o)
    (ii : am_mul Q e o i i n) : ¬ am_star Q e o i i := by
  intro fixed
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  obtain ⟨ei,ri⟩ := (early_star_iff sym loop run zero off).mp fixed
  obtain ⟨D,a,b,t,p,ea,step,be,et,ab⟩ := axis_skew_motion sym loop zero rot fe run cover both
    slide oe phase
  have nt := axis_sum_cancel_left sym loop zero rot fe run cover both en et am_refl
  have sq := early_mul_move sym loop run zero off ii am_refl am_refl nt
  have ra := early_adjoint sym loop run p ea be
  have rb := early_adjoint sym loop run (rb_shift_back (sc_swap sym p)) be ea
  have ae := (p.1.2.2 ea e).mp am_unit
  have row : SameRow Q a b := by
    rcases axis_two_roots sym loop zero rot fe run cover both slide oe ae
      (frame_direction.mp ei) (am_of p ea step) sq with ai|inv
    · have ib := axis_fixed_row sym loop run ri (am_rev ai) ra
      exact am_trans ai ib
    have ib := axis_sum_cancel_left sym loop zero rot fe run cover both inv ab am_refl
    have ia := axis_fixed_row sym loop run ri ib rb
    exact am_trans (am_rev ia) ib
  have te := rw_pair_congr p step be row
  exact ne (axis_sum_move sym et am_refl te am_refl)

end

/-! ## RHEarlyNorm -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j m p r t u v x y z : X}
variable {h : X}
variable {H G A R T : X → X → Prop}

/-- Every product with its adjoint is a square of a fixed scalar.
    Take the backward crossing of the original paired motion. -/
theorem early_norm_square (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e) (slide : Slide Q f T) (oe : T o e)
    (bd : am_star Q e o b d) (mul : am_mul Q e o b d u) :
    ∃ i, am_star Q e o i i ∧ am_mul Q e o i i u := by
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  rcases bd with ⟨bo,do'⟩|⟨H,G,r,eb,de⟩
  · exact ⟨o,am_star_zero,early_mul_move sym loop run zero off mul bo do' am_refl⟩
  have p := early_reflect sym loop run zero off r
  have closed := repeat_closure sym loop run
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  obtain ⟨A,_,m,_,_,sq⟩ := hs_cross_squares sym comm
    (fun h => hs_closure_axes zero sym closed h) (fun h => off (fun t => frame_direction.mpr (h t)))
    closed (fun z => z e loop) p
  obtain ⟨j,jb⟩ := p.2.1.2.1 b
  have dj := am_of (o := o) (rb_shift_back (sc_swap sym p)) de jb
  have db := early_mul_comm sym loop run zero off comm
    (frame_direction.mpr ((p.2.1.2.2 de e).mpr am_unit)) mul
  have ju := early_single sym loop run zero off dj db
  obtain ⟨i,ei⟩ := m.1.1 e
  obtain ⟨v,iv⟩ := m.1.1 i
  exact ⟨i,.inr ⟨_,_,pmv_of m,ei,ei⟩,early_mul_move sym loop run zero off (am_of m ei iv)
    am_refl am_refl (am_trans (sq e b j eb jb i v ei iv) ju)⟩

/-- A live order distinction and the exclusion of a self-cancelling
    unit rule out cancellation of the unit by a norm. -/
theorem early_norm_live (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j)
    (ne : ¬ AxisSum Q f o e e o) (bd : am_star Q e o b d)
    (mul : am_mul Q e o b d u) (sum : AxisSum Q f o e u a) : ¬ Origin Q a := by
  intro za
  have ao : SameRow Q a o := fun t => ⟨fun h => (za t h).elim,fun h => (zero t h).elim⟩
  have neg := axis_sum_move sym sum am_refl am_refl ao
  obtain ⟨i,fix,sq⟩ := early_norm_square sym loop zero rot fe run slide oe bd mul
  exact axis_no_fixed_root sym loop zero rot fe run cover both slide oe phase ne neg sq fix

end

/-! ## RHEarlyNormalizePair -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q D : X → X → Prop}
variable {e o f i j m p r t u v x y z : X}
variable {H G A R T : X → X → Prop}

/-- If r is fixed by the adjoint, rotating r in opposite senses
    gives an adjoint pair with zero sum and product r squared. -/
theorem axis_rotate_pair (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j)
    (fixed : am_star Q e o r r) (sq : am_mul Q e o r r u) :
    ∃ x y, am_star Q e o x y ∧ AxisSum Q f o y x o ∧ am_mul Q e o x y u := by
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  have er := ((early_star_iff sym loop run zero off).mp fixed).1
  obtain ⟨D,i,j,_,p,ei,_,je,_,ij⟩ := axis_skew_motion sym loop zero rot fe run cover both
    slide oe phase
  obtain ⟨x,rx⟩ := p.1.1 r
  obtain ⟨y,yr⟩ := p.1.2.1 r
  have ix := am_of (o := o) p ei rx
  have ri := early_mul_comm sym loop run zero off comm er ix
  have rj := early_mul_comm sym loop run zero off comm er (am_of (rb_shift_back p) je yr)
  have ro : am_mul Q e o r o o := early_mul_comm sym loop run zero off comm er am_zero_left
  have sum := axis_sum_distrib sym loop run zero off ij ri rj ro
  have product := early_compose sym loop run zero off ri (am_of p ei yr) sq
  have ey := (p.1.2.2 yr e).mpr (frame_direction.mp er)
  refine ⟨x,y,?_,axis_sum_comm sym loop zero rot fe run cover both slide oe sum ey,product⟩
  have ex := early_product_axis sym loop run zero off ix er
  obtain ⟨z,xz,_,_⟩ := raw_involution sym loop run ex
  have star : am_star Q e o i j := .inr ⟨D,D,pmv_of p,ei,je⟩
  have rz := early_star_product sym loop run zero off ix star fixed
    ((early_star_iff sym loop run zero off).mpr ⟨ex,xz⟩)
  have zy := early_single sym loop run zero off rz rj
  exact (early_star_iff sym loop run zero off).mpr ⟨ex,early_rename sym loop run xz zy⟩

/-- A cancellation inside two consecutive sums leaves the
    starting value unchanged. -/
theorem axis_sum_undo (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (yx : AxisSum Q f o y x o) (xu : AxisSum Q f o x u v) : AxisSum Q f o y v u := by
  obtain ⟨_,m,oy,xo⟩ := yx
  obtain ⟨t,vt⟩ := m.toParallel.total v
  have yv : AxisSum Q f o y v t := ⟨_,m,oy,vt⟩
  have tu := axis_sum_assoc sym loop zero rot fe run cover both ⟨_,m,oy,xo⟩ xu yv
    (axis_sum_left o f u)
  exact axis_sum_move sym yv am_refl am_refl tu

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
