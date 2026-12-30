import ModelMotion

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw

/-! ## ReturnMeetPositive -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h k x y z w v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P U : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- A disjoint pair of quiet neighbourhoods is incompatible with even one
contact at the reference by a point quiet at the other direction. -/
theorem mt_pos_common (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (quiet : sx_quiet Q e f)
    (off : ¬ Aligned Q e k) (ze : Q z e) (kz : sx_quiet Q k z)
    (dis : ∀ y, sx_quiet Q e y → sx_quiet Q k y → False) : False := by
  have ne := ex_live_e sym step
  refine mt_intersect sym step quiet (ex_live ne axes turn k) ?_ ?_ ze kz dis
  · intro t kt et
    exact off (ex_transitive sym axes turn ⟨t,et,fun _ => Iff.rfl⟩
      (total_aligned_flip ⟨t,kt,fun _ => Iff.rfl⟩))
  intro t kt w kw
  exact ex_transitive sym axes turn (total_aligned_flip ⟨t,kt,fun _ => Iff.rfl⟩)
    ⟨w,kw,fun _ => Iff.rfl⟩

/-- Under full radial coverage a positive axial reading forces each quiet
neighbour into a triangle of quiet directions, in the negative form
needed for propagation. Thus any returning layer contains, up to double
negation, all one-step and two-step quiet endpoints. -/
theorem mt_pos_layer (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (pos : ∃ t, Radial Q e t ∧ Q e t)
    (r : sx_layer Q e S) (se : S e) :
    (∀ y, sx_quiet Q e y → ¬¬ S y) ∧
    (∀ y z, sx_quiet Q e y → sx_quiet Q y z → ¬¬ S z) := by
  obtain ⟨t,rt,et⟩ := pos
  have live := ex_live (ex_live_e sym step) axes turn
  have atRef : Aligned Q e t := ⟨t,rt,fun _ => Iff.rfl⟩
  have both := r (fun U =>
      (∀ y, sx_quiet Q e y → ¬¬ U y) ∧
      (U e → ∀ y z, sx_quiet Q e y → sx_quiet Q y z → ¬¬ U z))
    ⟨fun _ h no => no h,fun h => (h _ rt et).elim⟩ (by
      intro U ih
      constructor
      · intro y ey no
        have off : ¬ Aligned Q e y := fun a =>
          ex_along sym axes turn (total_aligned_flip a) ey t rt et
        have yt := ex_along sym axes turn atRef (ex_reverse sym axes turn ey)
        apply mt_pos_common sym step turn axes ey off (sym _ _ et) yt
        intro z ez yz
        exact ih.1 _ ez fun uz => no ⟨z,live z,uz,ex_reverse sym axes turn yz⟩
      intro _ y z ey yz no
      exact ih.1 _ ey fun uy => no ⟨y,live y,uy,yz⟩)
  exact ⟨both.1,both.2 se⟩

/-- The isolating column has to lie along the reference direction, in
negative form. A quiet detour would otherwise make that column quiet
with itself and transfer the same failure of contact back to e. -/
theorem mt_pos_column (sym : ∀ x y, Q x y → Q y x)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (pos : ∃ t, Radial Q e t ∧ Q e t) (quiet : sx_quiet Q e f)
    (pin : ∀ z, S z → Q z k → z=e)
    (one : ∀ y, sx_quiet Q e y → ¬¬ S y)
    (two : ∀ y z, sx_quiet Q e y → sx_quiet Q y z → ¬¬ S z) : ¬¬ Aligned Q e k := by
  intro off
  obtain ⟨t,rt,et⟩ := pos
  have fk : sx_quiet Q f k := by
    intro z rz kz
    have ez := ex_along sym axes turn (show Aligned Q f z from ⟨z,rz,fun _ => Iff.rfl⟩) quiet
    apply one z ez
    intro sz
    exact (show sx_quiet Q e e from pin z sz (sym _ _ kz) ▸ ez) t rt et
  have kk : sx_quiet Q k k := by
    intro z rz kz
    have al : Aligned Q k z := ⟨z,rz,fun _ => Iff.rfl⟩
    apply two f z quiet (ex_along sym axes turn al fk)
    intro sz
    exact off (pin z sz (sym _ _ kz) ▸ total_aligned_flip al)
  obtain ⟨a,_,d,ka,ea⟩ := turn k
  have aa := rr_quiet d ka ka kk
  have ae := ex_along sym axes turn (total_aligned_flip ea) aa
  exact ex_along sym axes turn (total_aligned_flip ea) (ex_reverse sym axes turn ae) t rt et

/-- Any point incident to e but off its axis would have to be quiet
with no direction. Every point has a quiet direction by transport. -/
theorem mt_pos_touch (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (quiet : sx_quiet Q e f)
    (pin : ∀ z, S z → Q z k → z=e)
    (two : ∀ y z, sx_quiet Q e y → sx_quiet Q y z → ¬¬ S z)
    (ek : Aligned Q e k) (be : Q b e) (off : ¬ Aligned Q e b) : False := by
  have dis (y : X) (ey : sx_quiet Q e y) (by' : sx_quiet Q b y) : False := by
    obtain ⟨_,_,p,v⟩ := ex_orbit sym axes turn ek
    obtain ⟨z,bz⟩ := p.2.1.1 b
    have zk := sym _ _ ((p.2.2 v bz).mp (sym _ _ be))
    have al := p.2.1.aligned bz
    apply two y z ey (ex_along sym axes turn al (ex_reverse sym axes turn by'))
    intro sz
    exact off (pin z sz zk ▸ total_aligned_flip al)
  obtain ⟨a,_,d,ba,ea⟩ := turn b
  obtain ⟨z,zf⟩ := d.right f
  have fa := ex_along sym axes turn ea (ex_reverse sym axes turn quiet)
  have bz := rr_quiet d.flip ba zf (ex_reverse sym axes turn fa)
  apply dis z _ bz
  intro t rt zt
  have te := total_aligned_flip (show Aligned Q e t from ⟨t,rt,fun _ => Iff.rfl⟩)
  obtain ⟨_,_,p,v⟩ := ex_orbit sym axes turn te
  obtain ⟨w,zw⟩ := p.2.1.1 z
  have we := sym _ _ ((p.2.2 v zw).mp (sym _ _ zt))
  exact mt_pos_common sym step turn axes quiet off we
    (ex_along sym axes turn (p.2.1.aligned zw) bz) dis

theorem mt_positive (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (turns : co_turns Q e o)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (pos : ∃ t, Radial Q e t ∧ Q e t) : False := by
  obtain ⟨turn,f,_,quiet,_,_,trials⟩ := turns
  obtain ⟨S,k,r,se,_,pin⟩ := co_ref trials (mt_ne step free)
  obtain ⟨one,two⟩ := mt_pos_layer sym step turn axes pos r se
  apply mt_pos_column sym turn axes pos quiet pin one two
  intro ek
  obtain ⟨t,rt,et⟩ := pos
  have apart : ¬ Aligned Q e f :=
    fun ef => ex_along sym axes turn (total_aligned_flip ef) quiet t rt et
  apply apart
  refine ⟨f,.inr ?_,fun _ => Iff.rfl⟩
  rintro ⟨b,eb,fb⟩
  apply mt_pos_touch sym step turn axes quiet pin two ek (sym _ _ eb)
  intro al
  exact ex_along sym axes turn al (ex_reverse sym axes turn quiet) f (.inl rfl) (sym _ _ fb)

end

/-! ## ReturnFrameMarks -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {A B H J P T U : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- Opposite legs transport the displacement to any paired image with
a uniquely named row. This does not require an origin or a chart. -/
theorem cf_retarget (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (p : sc_pair Q H J) (et : H e t) (pin : ∀ z, SameRow Q t z → z=t) :
    ∃ b N, ex_shift Q t b N := by
  have par {A B : X → X → Prop} (m : sc_pair Q A B) : Generation.Parallel Q A :=
    ⟨m.1.1,m.1.2.1,fun _ x y => ⟨tn_same sym m x y,tn_same sym (tn_back m) x y⟩⟩
  have q := sc_swap sym p
  obtain ⟨b,ob⟩ := q.1.1 o
  refine ⟨b,_,chain_parallel (parallel_reverse (par q)) (chain_parallel step.1 (par p)),
    ⟨o,ob,e,step.2.1,et⟩,?_⟩
  rintro x y ⟨a,ax,c,ac,cy⟩
  rcases step.2.2 _ _ ac with ae|⟨i,ri,ci⟩
  · exact .inl ((q.2.2 ax et).mp ae)
  obtain ⟨j,ij⟩ := q.1.1 i
  have ej := (q.1.2.2 ij e).mp ⟨_,ri,fun _ => Iff.rfl⟩
  obtain ⟨u,ru,row⟩ := total_aligned_flip ((p.1.2.2 et j).mp (total_aligned_flip ej))
  refine .inr ⟨j,?_,(p.2.2 cy ij).mp ci⟩
  rcases ru with rfl|no
  · exact .inl (pin _ row).symm
  exact .inr fun ⟨z,tz,jz⟩ => no ⟨z,tz,(row z).mpr jz⟩

/-- If the marks coincide the axis is fully covered. The two local
turns then provide all alignments, even if the reference has duplicates. -/
theorem cf_covered (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b))
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a) :
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y := by
  intro y
  obtain ⟨x,xy⟩ := step.1.onto y
  rcases step.2.2 _ _ xy with xe|⟨t,rt,yt⟩
  · exact (loc _ _ xy xe).2
  obtain ⟨_,_,p,et⟩ := axes _ rt
  obtain ⟨w,wy⟩ := p.2.1.2.1 y
  have we := sym _ _ ((p.2.2 et wy).mpr (sym _ _ yt))
  obtain ⟨u,wu⟩ := step.1.total w
  obtain ⟨a,D,d,wa,ea,_⟩ := (loc w u wu we).1
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨_,_,m,ea'⟩ := ex_cover_axis axes ea
  have ab := (ir_aligned d wa yb).mp (p.2.1.aligned wy)
  exact ⟨b,D,d,yb,total_aligned_flip ((m.1.2.2 ea' b).mpr (total_aligned_flip ab))⟩

/-- If both marks were e, the displacement would fix e. It would
supply a different positive target t on the same axis. The isolated
return at t then gives the positive-column obstruction in its own frame. -/
theorem cf_marks (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b))
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D) : e≠o := by
  intro eq
  subst o
  obtain ⟨f,D,q,_,_,test⟩ := trial
  have no : ¬ Q e e := fun ee =>
    ((ex_contact_of sym step q).2 _ _ step.2.1).mp ee e (.inl rfl) ee
  obtain ⟨t,rt,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have ne : t≠e := fun eq => no (eq ▸ et)
  have axes (a) (ra : Radial Q e a) : ∃ P R, sc_pair Q P R ∧ P e a :=
    (co_axis test _ ra).elim (fun eq => ⟨_,_,sc_refl Q,eq.symm⟩) And.left
  have turn := cf_covered sym step loc axes
  obtain ⟨⟨_,_,p,move⟩,unique⟩ := (co_axis test t rt).resolve_left ne
  obtain ⟨_,_,S,k,m,w,st,_,pin,_⟩ := (test t rt).resolve_left ne
  obtain ⟨_,r,_⟩ := co_trace m w
  have l := sc_layer r
  have te := total_aligned_flip (show Aligned Q e t from ⟨_,rt,fun _ => Iff.rfl⟩)
  have along {a} := ex_along (k:=a) sym axes turn te
  have se : S e := l (fun A => A t → A e) along
    (fun _ _ ⟨a,na,ha,at'⟩ => ⟨a,na,ha,along at'⟩) st
  obtain ⟨a,b⟩ := mt_pos_layer sym step turn axes ⟨_,rt,et⟩ l se
  have back {y} (h : sx_quiet Q t y) : sx_quiet Q e y :=
    ex_reverse sym axes turn (along (ex_reverse sym axes turn h))
  have one := fun y (h : sx_quiet Q t y) => a y (back h)
  have two := fun y z (h : sx_quiet Q t y) => b y z (back h)
  have axes' (x) (rx : Radial Q t x) : ∃ P R, sc_pair Q P R ∧ P t x :=
    ex_orbit sym axes turn ⟨_,rx,fun _ => Iff.rfl⟩
  have turn' (x) : ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q t y := by
    obtain ⟨y,U,d,xy,ey⟩ := turn x
    exact ⟨y,U,d,xy,ex_transitive sym axes turn te ey⟩
  have qt := ex_reverse sym axes turn
    (ex_along sym axes turn (total_aligned_flip te) (ex_reverse sym axes turn q))
  obtain ⟨_,_,moved⟩ := cf_retarget sym step p move unique
  have re : Radial Q t e := .inr (fun ⟨z,tz,ez⟩ =>
    (rt.resolve_left (fun h => ne h.symm)) ⟨z,ez,tz⟩)
  apply mt_pos_column sym turn' axes' ⟨_,re,sym _ _ et⟩ qt pin one two
  intro tk
  have apart : ¬ Aligned Q t f :=
    fun tf => ex_along sym axes' turn' (total_aligned_flip tf) qt e re (sym _ _ et)
  apply apart
  refine ⟨f,.inr ?_,fun _ => Iff.rfl⟩
  rintro ⟨z,tz,fz⟩
  apply mt_pos_touch sym moved turn' axes' qt pin two tk (sym _ _ tz)
  intro al
  exact ex_along sym axes' turn' al (ex_reverse sym axes' turn' qt) f (.inl rfl) (sym _ _ fz)

end

/-! ## ReturnMeetException -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h k l m x y z u t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}
variable {A P : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- Even the selected transverse trial already rules out a regular
paired image of the reference at every radial target. -/
theorem mt_no_cover (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (turns : co_turns Q e o) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a := by
  intro axes
  have self : sx_quiet Q e e :=
    fun t rt et => mt_positive sym step free turns axes ⟨t,rt,et⟩
  obtain ⟨_,_,_,_,_,test⟩ := turns.2
  obtain ⟨S,k,l,_,ek,pin⟩ := co_ref test (mt_ne step free)
  have all := l (fun A => ∀ z, sx_quiet Q e z → A z) (fun _ h => h)
    (fun _ h z ez => ⟨e,ex_live_e sym step,h e self,ez⟩)
  have unique : ∀ z, sx_quiet Q e z → Q z k → z=e :=
    fun z ez => pin z (all z ez)
  obtain ⟨y,ky⟩ := step.1.total k
  exact mt_preserved_false sym step turns.1 axes self ek unique ky
    (mt_transport sym axes turns.1 step self ek unique ky)

theorem mt_exception (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (turns : co_turns Q e o)
    (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a) :
    e≠o ∧ (¬ ∃ z, Q e z ∧ Q o z) ∧ (¬ ∃ P R, sc_pair Q P R ∧ P e o) ∧
    rb_still Q o := by
  have no := mt_no_cover sym step free turns
  have lost : ¬ ∃ P R, sc_pair Q P R ∧ P e o :=
    fun p => no fun _ r => (loc _ r).elim (fun eq => eq.symm ▸ p) id
  have neq : e≠o := fun eq => lost ⟨_,_,sc_refl Q,eq⟩
  have miss : ¬ ∃ z, Q e z ∧ Q o z := by
    intro t
    apply no
    intro a ra
    exact (loc _ ra).resolve_left fun eq =>
      (ra.resolve_left (fun h => neq (h.trans eq))) (eq.symm ▸ t)
  refine ⟨neq,miss,lost,?_⟩
  intro P R p z oz
  obtain ⟨a,ra,row⟩ := (p.1.2.2 oz e).mp ⟨o,.inr miss,fun _ => Iff.rfl⟩
  rcases loc a ra with eq|⟨_,_,m,ea⟩
  · exact eq ▸ row
  obtain ⟨_,n,go⟩ := ge_saturate m
  exact (lost ⟨_,_,sc_join n (rb_shift_back p),z,go _ _ _ ea row,oz⟩).elim

theorem mt_moving (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turns : co_turns Q e o)
    (axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (fixed : rb_still Q o) (move : ¬ rb_still Q e) : Origin Q o := by
  obtain ⟨f,_,q,d,fe,_⟩ := turns.2
  have nf : ¬ Origin Q f := fun h => ex_live_e sym step ((d.origin fe).mp h)
  obtain ⟨m,oe,alt⟩ := step
  obtain ⟨b,bf⟩ := m.onto f
  have be := (alt _ _ bf).resolve_right fun ⟨a,ra,fa⟩ => q _ ra fa
  have alone (x : X) (ox : Q o x) : x=o := by
    have stop := rb_still_next sym fixed ox
    have rx : Radial Q e x := by
      right
      rintro ⟨k,ek,xk⟩
      exact move (rb_still_next sym (rb_still_next sym stop xk) (sym _ _ ek))
    rcases axis x rx with eq|⟨_,_,p,ex⟩
    · exact eq
    have row := stop _ _ (rb_shift_back p) e ex
    obtain rfl := rx.resolve_right fun miss =>
      miss ⟨b,sym _ _ be,(row b).mpr (sym _ _ be)⟩
    exact (move stop).elim
  intro t ot
  have oo : Q o o := alone t ot ▸ ot
  apply nf
  intro u fu
  have uf := sym _ _ fu
  apply q u _ fu
  right
  rintro ⟨k,ek,uk⟩
  have ko : Radial Q k o := by
    right
    rintro ⟨z,kz,oz⟩
    obtain rfl := alone z oz
    exact move (rb_still_next sym (rb_still_next sym fixed (sym _ _ kz)) (sym _ _ ek))
  obtain ⟨x,xu⟩ := m.onto u
  have same := (m.compare (fun z => z e (sym _ _ ek)) oe xu).mpr (rb_shift_meet sym ek uk)
  obtain rfl := alone x (sym _ _ ((same o ko).mp oo))
  exact q e (.inl rfl) (sym _ _ ((dc_parallel_row sym m oe xu (fun _ => Iff.rfl) f).mpr uf))

end

/-! ## ReturnMeetProbe -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d i j k l m x y w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {H J : X → X → Prop}

/-- The selected trial extends to all pairs before any growth law. -/
theorem mt_every (g : co_stage Q e o) (d : Bridge Q Q D)
    (t : co_trials Q e o D) (m : sc_pair Q M N) : rs_natural Q D M := by
  obtain ⟨_,step⟩ := g.2.2.1
  have ne := ex_live_e g.1 step
  have neq : e≠o := fun eq => ne (eq.symm ▸ g.2.1)
  have ax := co_axis t
  have out := co_outside g.1 t neq
  obtain ⟨a,ea⟩ := m.1.1 e
  have ra := co_radial ax neq (m.1.aligned ea)
  obtain ⟨H,J,_,_,p,w,_,_,_,c⟩ := (t _ ra).resolve_left
    (fun eq => ne ((sc_origin m ea).mpr (eq.symm ▸ g.2.1)))
  obtain ⟨W,r,ha⟩ := co_trace p w
  have l : rs_natural Q D H := by
    intro x y i j k xi xy yk ij
    exact co_natural g.1 (g.2.1) ne ax out g.2.2.2.1 d p c xi xy yk ij
  have u := sc_pair_run r p
  intro x y i j k xi xy yk ij
  exact rs_transfer d u (fun xy xz => ge_determined g.1
    (fun _ q => (ax _ q).imp id And.left) (fun _ => co_radial ax neq)
    out m u ea ha (fun _ => Iff.rfl) xy xz) (co_iterate d p l r) xi xy yk ij

theorem mt_probes (g : co_stage Q e o) (d : Bridge Q Q D)
    (t : co_trials Q e o D) : sc_turn Q D := by
  refine ⟨d.left,d.right,?_⟩
  intro x y u v xu yv M N m
  obtain ⟨a,ya⟩ := m.1.1 y
  obtain ⟨b,vb⟩ := m.1.1 v
  obtain ⟨c,ac⟩ := d.left a
  have row := mt_every g d t m yv ya ac vb
  have move : Q u c ↔ Q u b :=
    ⟨fun r => g.1 _ _ ((row u).mp (g.1 _ _ r)),fun r => g.1 _ _ ((row u).mpr (g.1 _ _ r))⟩
  exact (rb_hit g.1 m ya x).trans ((d.edge xu ac).trans (move.trans (rb_hit g.1 m vb u).symm))

end

/-! ## ReturnMeetStillFrame -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o b d h i k l x y z w u t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {T : X → X → Prop} {S : X → Prop}

/-- In a stationary reference frame the displacement exchanges the two
marks. We test the possibility that the exception has a contact.
There are exactly three possible comparisons on this direction. -/
theorem mt_st_frame (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (contactO : ∃ t, Q o t) (turns : co_turns Q e o)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (fixed : rb_still Q e) :
    (∀ x, Radial Q e x → x=e ∨ x=o) ∧
    (∀ x, ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o)) ∧
    Q e e ∧ ¬ Q o e ∧ ¬ Q o o ∧ M e o ∧ (∃ t, Q o t) ∧
    (∀ x, Q x e ∨ Q x o ∨ sx_quiet Q e x) ∧
    (∀ x y, M x y → (Q x e ↔ sx_quiet Q e y)) ∧
    (∃ f k, sx_quiet Q f e ∧ Q e k ∧ ∀ x, sx_quiet Q f x → Q x k → x=e) := by
  obtain ⟨turn,f,_,q,_,_,test⟩ := turns
  have ne := ex_live_e sym step
  have neq : e≠o := fun eq => free (eq ▸ step.2.1)
  have axis (x : X) (r : Radial Q e x) : x=e ∨ x=o := by
    rcases co_axis test _ r with eq|⟨⟨_,_,p,ex⟩,_⟩
    · exact .inr eq
    have same := fixed _ _ p _ ex
    exact .inl (r.resolve_right fun h => ne fun t et => h ⟨t,et,(same _).mp et⟩).symm
  have spin : ∀ x, ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o) := by
    intro x
    obtain ⟨y,D,d,xy,z,r,row⟩ := turn x
    obtain ⟨T,g,l⟩ := ex_bridge sym d
    exact ⟨T,z,g,l x y z xy (fun i => (row i).symm),axis _ r⟩
  have contact := (ex_contact_of sym step q).2
  have no : ¬ Q o e := fun oe => (contact o e step.2.1).mp oe o (.inr miss) (sym _ _ oe)
  obtain ⟨t,r,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have te := (axis _ r).resolve_right fun h => no (h ▸ sym _ _ et)
  have ee : Q e e := te ▸ et
  obtain ⟨y,ey⟩ := step.1.total e
  have ry : Radial Q e y := by
    right
    rintro ⟨k,ek,yk⟩
    have same := (step.1.compare (fun h => h e (sym _ _ ek)) step.2.1 ey).mpr (rb_shift_meet sym ek yk)
    exact miss ⟨k,ek,(same k (.inl rfl)).mpr ek⟩
  have yo := (axis _ ry).resolve_left fun eq => free (eq ▸ ey)
  subst y
  have oo := (contact e o ey).mp ee o (.inr miss)
  refine ⟨axis,spin,ee,no,oo,ey,?_,?_,contact,?_⟩
  · exact contactO
  · intro x
    obtain ⟨u,ux⟩ := step.1.onto x
    rcases step.2.2 _ _ ux with ue|⟨w,rw,xw⟩
    · exact .inr (.inr ((contact _ _ ux).mp ue))
    exact (axis w rw).elim (fun s => .inl (s ▸ xw)) (fun s => .inr (.inl (s ▸ xw)))
  obtain ⟨S,k,l,se,ek,pin⟩ := co_ref test neq
  obtain ⟨b,_,be,all⟩ := er_last l ne se
  exact ⟨b,k,be,ek,fun x h => pin x (all x h)⟩

end

/-! ## ReturnMeetStillSupply -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h l x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {U : X → X → Prop}

theorem mt_st_bridge (d : mt_st_dir Q e o) (h : Bridge Q Q D)
    (ea : D e a) (ob : D o b) : mt_st_dir Q a b := by
  obtain ⟨ee,oe,oo,⟨u,ou⟩,miss,axis,answers⟩ := d
  obtain ⟨v,uv⟩ := h.left u
  refine ⟨(h.edge ea ea).mp ee,fun ba => oe ((h.edge ob ea).mpr ba),
    fun bb => oo ((h.edge ob ob).mpr bb),⟨_,(h.edge ob uv).mp ou⟩,?_,?_,?_⟩
  · rintro ⟨x,ax,bx⟩
    obtain ⟨y,yx⟩ := h.right x
    exact miss ⟨_,(h.edge ea yx).mpr ax,(h.edge ob yx).mpr bx⟩
  · intro x rx
    obtain ⟨y,yx,_,ry⟩ := h.flip.ray ea rx
    exact (axis y ry).imp (ir_push_row h yx ea).mp (ir_push_row h yx ob).mp
  intro x
  obtain ⟨y,yx⟩ := h.right x
  exact (answers y).imp (h.edge yx ea).mp (Or.imp (h.edge yx ob).mp (rr_quiet h ea yx))

/-- Every point belongs to a two-label direction. Each such direction
admits a parallel three-cycle built from conjugates of the displacement. -/
theorem mt_st_supply (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (contactO : ∃ t, Q o t) (turns : co_turns Q e o)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (fixed : rb_still Q e) :
    mt_st_dir Q e o ∧ (∀ x, ¬ Origin Q x) ∧
    (∀ x, ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b)) ∧
    (∀ a b, mt_st_dir Q a b → ∃ M, mt_st_rot Q M ∧ ∀ x y, M x y → ¬ Same Q a x y) := by
  obtain ⟨axis,spin,ee,no,oo,eo,live,cases',_,_⟩ := mt_st_frame sym step free contactO turns miss fixed
  have d : mt_st_dir Q e o := by
    refine ⟨ee,no,oo,live,miss,?_,cases'⟩
    intro x rx
    rcases axis _ rx with eq|eq
    · subst x
      exact .inl (fun _ => Iff.rfl)
    subst x
    exact .inr (fun _ => Iff.rfl)
  have cover (x : X) : ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) := by
    obtain ⟨D,y,g,xy,c⟩ := spin x
    rcases c with eq|eq
    · subst y
      obtain ⟨b,bo⟩ := g.right o
      exact ⟨x,b,mt_st_bridge d g.flip xy bo,.inl rfl⟩
    subst y
    obtain ⟨a,ae⟩ := g.right e
    exact ⟨a,x,mt_st_bridge d g.flip ae xy,.inr rfl⟩
  refine ⟨d,?_,cover,?_⟩
  · intro x nx
    obtain ⟨a,b,l,c⟩ := cover x
    rcases c with eq|eq
    · exact nx a (eq.symm ▸ l.1)
    obtain ⟨t,bt⟩ := l.2.2.2.1
    exact nx t (eq.symm ▸ bt)
  intro a b dir
  obtain ⟨N,n,ab,ba⟩ := mt_st_swap sym d spin step.1 eo step.2.1 dir
  obtain ⟨t,bt⟩ := dir.2.2.2.1
  obtain ⟨x,y,r,c⟩ := cover t
  obtain ⟨U,u,xy,yx⟩ := mt_st_swap sym d spin step.1 eo step.2.1 r
  rcases c with eq|eq
  · subst t
    exact mt_st_product sym dir n ab ba u xy yx (sym _ _ bt)
      (fun yb => r.2.2.2.2.1 ⟨b,sym _ _ bt,yb⟩)
  subst t
  exact mt_st_product sym dir n ab ba u yx xy (sym _ _ bt)
    (fun xb => r.2.2.2.2.1 ⟨b,xb,sym _ _ bt⟩)

end

/-! ## ReturnMeetStationary -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h k x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {M N : X → X → Prop}
variable {T : X → X → Prop}

/-- The final quiet layer and its isolated contact give two readings
which identify e. Their independent cycles would force nine rows. -/
theorem mt_not_still (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (contactO : ∃ t, Q o t) (turns : co_turns Q e o)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) : ¬ rb_still Q e := by
  intro fixed
  obtain ⟨de,_,cover,rotate⟩ := mt_st_supply sym step free contactO turns miss fixed
  obtain ⟨_,_,_,_,_,_,_,_,_,f,k,fe,ek,pin⟩ := mt_st_frame sym step free contactO turns miss fixed
  obtain ⟨a,b,ab,p⟩ := cover f
  obtain ⟨c,d,cd,q⟩ := cover k
  have iso (x : X) (u : Same Q a e x) (v : Same Q c e x) : x=e := by
    have fu : Same Q f e x := p.elim (fun h => h.symm ▸ u)
      (fun h => h.symm ▸ mt_mate_same sym rotate ab u)
    have kv : Same Q k e x := q.elim (fun h => h.symm ▸ v)
      (fun h => h.symm ▸ mt_mate_same sym rotate cd v)
    exact pin x (fun t rt xt => fe t rt ((fu t rt).mpr xt)) ((kv k (.inl rfl)).mp ek)
  apply mt_free sym cover rotate de ab cd iso
  intro N s hold swing
  apply mt_free sym cover rotate de cd ab (fun x v u => iso x u v)
  intro T r keep move
  exact mt_nine sym cover rotate ab cd iso r move keep s swing hold

end

/-! ## ReturnMeetOrigin -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a x y t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}

/-- The exception must have no contacts. A contact there would force
the impossible stationary frame or make it the unique isolated loop. -/
theorem mt_origin (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (turns : co_turns Q e o) : Origin Q o := by
  obtain ⟨_,_,_,_,_,test⟩ := turns.2
  have loc := fun a r => (co_axis test a r).imp id And.left
  obtain ⟨_,miss,_,fixed⟩ := mt_exception sym step free turns loc
  intro t ot
  have move := mt_not_still sym step free ⟨t,ot⟩ turns miss
  exact mt_moving sym step turns loc fixed move t ot

theorem mt_stage (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (turns : co_turns Q e o) : co_stage Q e o := by
  obtain ⟨_,_,_,_,_,test⟩ := turns.2
  exact ⟨sym,mt_origin sym step free turns,⟨M,step⟩,turns.1,co_axis test⟩

theorem mt_initial (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (turns : co_turns Q e o) : ct_axis Q e o := by
  have st := mt_stage sym step free turns
  obtain ⟨_,_,_,_,_,test⟩ := turns.2
  obtain ⟨_,_,r,se,ek,pin⟩ := co_ref test (mt_ne step free)
  have ne := ex_live_e sym step
  obtain ⟨f,nf,fe,_⟩ := er_last r ne se
  have ef := co_reverse st ne fe
  exact ⟨⟨_,sc_layer (sc_twice Q e),⟨f,nf,ef,fe⟩,co_one_time st r se ek pin⟩,co_axis test⟩

end

/-! ## ReturnFrameAlign -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h k m x y z u t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P T : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- Transfer a turn at a contact with e along a paired motion. The
turn on the original label serves again at the displaced label. -/
theorem cf_transfer (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b))
    (axis : pj_axis Q e o) (p : sc_pair Q P T) (et : P e t) (yt : Q y t) :
    ∃ b D, Bridge Q Q D ∧ D y b ∧ Aligned Q e b := by
  obtain ⟨x,xy⟩ := p.2.1.2.1 y
  have xe := sym _ _ ((p.2.2 et xy).mpr (sym _ _ yt))
  obtain ⟨u,xu⟩ := step.1.total x
  obtain ⟨a,D,d,xa,ea,ne⟩ := (loc x u xu xe).1
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨⟨_,_,m,ea'⟩,_⟩ := (axis a (co_radial axis (mt_ne step free) ea)).resolve_left ne
  have ab := (ir_aligned d xa yb).mp (p.2.1.aligned xy)
  exact ⟨b,D,d,yb,total_aligned_flip ((m.1.2.2 ea' b).mpr (total_aligned_flip ab))⟩

/-- With the local turns it is already impossible that the reference
reaches every radial label. Such coverage would propagate turns
everywhere, contradicting the isolated contact test. -/
theorem cf_no_cover (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b))
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D) :
    ¬ ∀ t, Radial Q e t → ∃ P R, sc_pair Q P R ∧ P e t := by
  intro all
  refine mt_no_cover sym step free ⟨?_,trial⟩ all
  obtain ⟨_,_,_,_,_,test⟩ := trial
  intro y
  obtain ⟨x,xy⟩ := step.1.onto y
  rcases step.2.2 _ _ xy with xe|⟨t,rt,yt⟩
  · exact (loc _ _ xy xe).2
  obtain ⟨_,_,m,et⟩ := all t rt
  exact cf_transfer sym step free loc (co_axis test) m et yt

/-- The uncovered label is radial and fixed on rows by all pairs. -/
theorem cf_exception
    (no : ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a) :
    e≠o ∧ (¬ ∃ z, Q e z ∧ Q o z) ∧ (¬ ∃ P R, sc_pair Q P R ∧ P e o) ∧
    rb_still Q o := by
  have lost : ¬ ∃ P R, sc_pair Q P R ∧ P e o :=
    fun p => no fun _ r => (loc _ r).elim (fun eq => eq.symm ▸ p) id
  have neq : e≠o := fun eq => lost ⟨_,_,sc_refl Q,eq⟩
  have miss : ¬ ∃ z, Q e z ∧ Q o z := by
    intro t
    apply no
    intro a ra
    exact (loc _ ra).resolve_left fun eq =>
      (ra.resolve_left (fun h => neq (h.trans eq))) (eq.symm ▸ t)
  refine ⟨neq,miss,lost,?_⟩
  intro P R p z oz
  obtain ⟨a,ra,row⟩ := (p.1.2.2 oz e).mp ⟨o,.inr miss,fun _ => Iff.rfl⟩
  rcases loc a ra with eq|⟨_,_,m,ea⟩
  · exact eq ▸ row
  obtain ⟨_,n,go⟩ := ge_saturate m
  exact (lost ⟨_,_,sc_join n (rb_shift_back p),z,go _ _ _ ea row,oz⟩).elim

/-- The moving case of the earlier exception argument needs only the
transverse motion. No global alignment has been established yet. -/
theorem cf_moving (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D)
    (axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (fixed : rb_still Q o) (move : ¬ rb_still Q e) : Origin Q o := by
  obtain ⟨f,_,q,d,fe,_⟩ := trial
  have nf : ¬ Origin Q f := fun h => ex_live_e sym step ((d.origin fe).mp h)
  obtain ⟨m,oe,alt⟩ := step
  obtain ⟨b,bf⟩ := m.onto f
  have be := (alt _ _ bf).resolve_right fun ⟨a,ra,fa⟩ => q _ ra fa
  have alone (x : X) (ox : Q o x) : x=o := by
    have stop := rb_still_next sym fixed ox
    have rx : Radial Q e x := by
      right
      rintro ⟨k,ek,xk⟩
      exact move (rb_still_next sym (rb_still_next sym stop xk) (sym _ _ ek))
    rcases axis x rx with eq|⟨_,_,p,ex⟩
    · exact eq
    have row := stop _ _ (rb_shift_back p) e ex
    obtain rfl := rx.resolve_right fun miss =>
      miss ⟨b,sym _ _ be,(row b).mpr (sym _ _ be)⟩
    exact (move stop).elim
  intro t ot
  have oo : Q o o := alone t ot ▸ ot
  apply nf
  intro u fu
  have uf := sym _ _ fu
  apply q u _ fu
  right
  rintro ⟨k,ek,uk⟩
  have ko : Radial Q k o := by
    right
    rintro ⟨z,kz,oz⟩
    obtain rfl := alone z oz
    exact move (rb_still_next sym (rb_still_next sym fixed (sym _ _ kz)) (sym _ _ ek))
  obtain ⟨x,xu⟩ := m.onto u
  have same := (m.compare (fun z => z e (sym _ _ ek)) oe xu).mpr (rb_shift_meet sym ek uk)
  obtain rfl := alone x (sym _ _ ((same o ko).mp oo))
  exact q e (.inl rfl) (sym _ _ ((dc_parallel_row sym m oe xu (fun _ => Iff.rfl) f).mpr uf))

/-- A local bridge at each neighbour suffices to exclude a contact
at the exception when e is stationary. Every path of length two
from e can be returned to e. Therefore every label without a loop
must be o, so every bridge fixes o. -/
theorem cf_stationary (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b))
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (fixed : rb_still Q e) : Origin Q o := by
  obtain ⟨_,_,q,_,_,test⟩ := trial
  have ne := ex_live_e sym step
  have neq := mt_ne step free
  have axis (x : X) (r : Radial Q e x) : x=e ∨ x=o := by
    rcases co_axis test _ r with eq|⟨⟨_,_,p,ex⟩,_⟩
    · exact .inr eq
    have same := fixed _ _ p _ ex
    exact .inl (r.resolve_right fun h => ne fun t et => h ⟨t,et,(same _).mp et⟩).symm
  have contact := (ex_contact_of sym step q).2
  have no : ¬ Q o e := fun oe => (contact o e step.2.1).mp oe o (.inr miss) (sym _ _ oe)
  obtain ⟨t,r,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have te := (axis _ r).resolve_right fun h => no (h ▸ sym _ _ et)
  have ee : Q e e := te ▸ et
  obtain ⟨y,ey⟩ := step.1.total e
  have ry : Radial Q e y := by
    right
    rintro ⟨k,ek,yk⟩
    have same := (step.1.compare (fun h => h e (sym _ _ ek)) step.2.1 ey).mpr (rb_shift_meet sym ek yk)
    exact miss ⟨k,ek,(same k (.inl rfl)).mpr ek⟩
  have yo := (axis _ ry).resolve_left fun eq => free (eq ▸ ey)
  subst y
  have oo := (contact e o ey).mp ee o (.inr miss)
  have one (x : X) (xe : Q x e) : ∃ D, Bridge Q Q D ∧ D x e := by
    obtain ⟨u,xu⟩ := step.1.total x
    obtain ⟨a,D,d,xa,ea,away⟩ := (loc x u xu xe).1
    exact ⟨D,d,((axis a (co_radial (co_axis test) neq ea)).resolve_right away) ▸ xa⟩
  have two (x z : X) (ez : Q e z) (xz : Q x z) : ∃ D, Bridge Q Q D ∧ D x e := by
    obtain ⟨D,d,ze⟩ := one _ (sym _ _ ez)
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨T,m,ue⟩ := one u ((d.edge xu ze).mp xz)
    exact ⟨_,rr_compose d m,u,xu,ue⟩
  have only (x : X) (off : ¬ Q x x) : x=o := by
    refine (axis x (.inr ?_)).resolve_left (fun eq => off (eq.symm ▸ ee))
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    exact off ((d.edge xe xe).mpr ee)
  intro x ox
  have rx : Radial Q e x := by
    right
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    obtain ⟨b,ob⟩ := d.left o
    have bo := only b (fun loop => oo ((d.edge ob ob).mpr loop))
    exact no (bo ▸ (d.edge ob xe).mp ox)
  exact (axis x rx).elim (fun eq => no (eq ▸ ox)) (fun eq => oo (eq ▸ ox))

/-- Derive the empty row before using global turns. -/
theorem cf_origin (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b))
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D) : Origin Q o := by
  have no := cf_no_cover sym step free loc trial
  have axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a := by
    obtain ⟨_,_,_,_,_,test⟩ := trial
    exact fun _ r => (co_axis test _ r).imp id And.left
  obtain ⟨_,miss,_,fixed⟩ := cf_exception no axis
  intro t ot
  have move : ¬ rb_still Q e := fun q => cf_stationary sym step free loc trial miss q t ot
  exact cf_moving sym step trial axis fixed move t ot

/-- The only two requests for alignment are at the ends of a step
starting on the reference contact row. -/
theorem cf_turns (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b))
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D) : co_turns Q e o := by
  have zero := cf_origin sym step free loc trial
  refine ⟨?_,trial⟩
  obtain ⟨_,_,_,_,_,test⟩ := trial
  intro y
  obtain ⟨x,xy⟩ := step.1.onto y
  rcases step.2.2 _ _ xy with xe|⟨t,rt,yt⟩
  · exact (loc _ _ xy xe).2
  rcases co_axis test t rt with eq|⟨⟨_,_,m,et⟩,_⟩
  · exact (zero _ (eq ▸ sym _ _ yt)).elim
  exact cf_transfer sym step free loc (co_axis test) m et yt

/-- A contact at the old label keeps its aligned image away from
the exception, since that row is empty. -/
theorem cf_align (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (turns : co_turns Q e o) :
    ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b) := by
  have zero := mt_origin sym step free turns
  intro x y _ xe
  obtain ⟨a,D,d,xa,ea⟩ := turns.1 x
  exact ⟨⟨a,D,d,xa,ea,fun eq => (d.origin xa).mpr (eq.symm ▸ zero) e xe⟩,turns.1 y⟩

/-- The displacement cannot fix e. The reverse parallel relation
would give identical rows at the two distinct marks. -/
theorem cf_free (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M) (ne : e≠o)
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D) : ¬ M e e := by
  obtain ⟨_,_,_,_,_,test⟩ := trial
  intro ee
  have row : SameRow Q e o :=
    dc_parallel_row sym (parallel_reverse step.1) ee step.2.1 (fun _ => Iff.rfl)
  exact ne (((co_axis test e (.inl rfl)).resolve_left ne).2 o row).symm

end

/-! ## ReturnStillVisit -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {H T : X → X → Prop}
variable {g : X}

theorem still_split (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : still_rot Q M) :
    (∀ x y, M x y → Same Q a x y) ∨ (∀ x y, M x y → ¬ Same Q a x y) := by
  rcases r.2 a b d with h|h|h
  · exact .inl h
  · exact .inr fun _ _ xy => mt_shift_neq sym d (h _ _ xy)
  right
  intro x y xy eq
  obtain ⟨u,v,w⟩ := h _ _ xy
  exact mt_shift_neq sym d (x:=y) (y:=x) ⟨v.symm,w.symm,u.symm⟩ (fun t rt => (eq t rt).symm)

theorem still_join (sym : ∀ x y, Q x y → Q y x)
    (r : still_rot Q M) (s : still_rot Q N) : still_rot Q (Chain M N) := by
  refine ⟨pmx_join r.1 s.1,?_⟩
  intro a b d
  rcases r.2 _ _ d with g|g|g <;> rcases s.2 _ _ d with h|h|h
  · left
    rintro x z ⟨y,xy,yz⟩
    have p := (mt_colours sym d).mp (g x y xy)
    have q := (mt_colours sym d).mp (h y z yz)
    exact (mt_colours sym d).mpr ⟨p.1.trans q.1, p.2.1.trans q.2.1, p.2.2.trans q.2.2⟩
  · right; left
    rintro x z ⟨y,xy,yz⟩
    have p := (mt_colours sym d).mp (g x y xy)
    have q := h y z yz
    exact ⟨p.1.trans q.1, p.2.1.trans q.2.1, p.2.2.trans q.2.2⟩
  · right; right
    rintro x z ⟨y,xy,yz⟩
    have p := (mt_colours sym d).mp (g x y xy)
    have q := h y z yz
    exact ⟨p.1.trans q.1, p.2.1.trans q.2.1, p.2.2.trans q.2.2⟩
  · right; left
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := (mt_colours sym d).mp (h y z yz)
    exact ⟨p.1.trans q.2.1, p.2.1.trans q.2.2, p.2.2.trans q.1⟩
  · right; right
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := h y z yz
    exact ⟨p.1.trans q.2.1, p.2.1.trans q.2.2, p.2.2.trans q.1⟩
  · left
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := h y z yz
    exact (mt_colours sym d).mpr ⟨p.1.trans q.2.1, p.2.1.trans q.2.2, p.2.2.trans q.1⟩
  · right; right
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := (mt_colours sym d).mp (h y z yz)
    exact ⟨p.1.trans q.2.2, p.2.1.trans q.1, p.2.2.trans q.2.1⟩
  · left
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := h y z yz
    exact (mt_colours sym d).mpr ⟨p.1.trans q.2.2, p.2.1.trans q.1, p.2.2.trans q.2.1⟩
  · right; left
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := h y z yz
    exact ⟨p.1.trans q.2.2, p.2.1.trans q.1, p.2.2.trans q.2.1⟩

theorem still_distinct (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : still_rot Q M)
    (move : ∀ x y, M x y → ¬ Same Q a x y) (xy : M x y) (yz : M y z) :
    ¬ Same Q a x y ∧ ¬ Same Q a x z ∧ ¬ Same Q a y z := by
  refine ⟨move _ _ xy,?_,move _ _ yz⟩
  rcases r.2 _ _ d with h|h|h
  · exact (move _ _ xy (h _ _ xy)).elim
  · have p := h _ _ xy
    have q := h _ _ yz
    intro eq
    exact mt_shift_neq sym d (x:=z) (y:=x)
      ⟨(p.2.1.trans q.2.2).symm,(p.2.2.trans q.1).symm,(p.1.trans q.2.1).symm⟩
      (fun t rt => (eq _ rt).symm)
  have p := h _ _ xy
  have q := h _ _ yz
  exact mt_shift_neq sym d ⟨p.1.trans q.2.2,p.2.1.trans q.1,p.2.2.trans q.2.1⟩

theorem still_visit (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : still_rot Q M)
    (move : ∀ x y, M x y → ¬ Same Q a x y) (xy : M x y) (yz : M y z) (t : X) :
    Same Q a x t ∨ Same Q a y t ∨ Same Q a z t := by
  rcases r.2 _ _ d with h|h|h
  · exact (move _ _ xy (h _ _ xy)).elim
  · have p := h _ _ xy
    have q := h _ _ yz
    rcases d.2.2.2.2.2.2 x with hx|hx|hx <;> rcases d.2.2.2.2.2.2 t with ht|ht|ht
    · exact .inl (mt_equal sym d (.inl (⟨hx,ht⟩)))
    · exact .inr (.inl (mt_equal sym d (.inr (.inl (⟨p.1.mp hx,ht⟩)))))
    · exact .inr (.inr (mt_equal sym d (.inr (.inr (⟨q.2.1.mp (p.1.mp hx),ht⟩)))))
    · exact .inr (.inr (mt_equal sym d (.inl (⟨q.2.2.mp (p.2.1.mp hx),ht⟩))))
    · exact .inl (mt_equal sym d (.inr (.inl (⟨hx,ht⟩))))
    · exact .inr (.inl (mt_equal sym d (.inr (.inr (⟨p.2.1.mp hx,ht⟩)))))
    · exact .inr (.inl (mt_equal sym d (.inl (⟨p.2.2.mp hx,ht⟩))))
    · exact .inr (.inr (mt_equal sym d (.inr (.inl (⟨q.1.mp (p.2.2.mp hx),ht⟩)))))
    · exact .inl (mt_equal sym d (.inr (.inr (⟨hx,ht⟩))))
  · have p := h _ _ xy
    have q := h _ _ yz
    rcases d.2.2.2.2.2.2 x with hx|hx|hx <;> rcases d.2.2.2.2.2.2 t with ht|ht|ht
    · exact .inl (mt_equal sym d (.inl (⟨hx,ht⟩)))
    · exact .inr (.inr (mt_equal sym d (.inr (.inl (⟨q.2.2.mp (p.1.mp hx),ht⟩)))))
    · exact .inr (.inl (mt_equal sym d (.inr (.inr (⟨p.1.mp hx,ht⟩)))))
    · exact .inr (.inl (mt_equal sym d (.inl (⟨p.2.1.mp hx,ht⟩))))
    · exact .inl (mt_equal sym d (.inr (.inl (⟨hx,ht⟩))))
    · exact .inr (.inr (mt_equal sym d (.inr (.inr (⟨q.1.mp (p.2.1.mp hx),ht⟩)))))
    · exact .inr (.inr (mt_equal sym d (.inl (⟨q.2.1.mp (p.2.2.mp hx),ht⟩))))
    · exact .inr (.inl (mt_equal sym d (.inr (.inl (⟨p.2.2.mp hx,ht⟩)))))
    · exact .inl (mt_equal sym d (.inr (.inr (⟨hx,ht⟩))))

theorem still_correct (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (r : still_rot Q M) (m : ∀ x y, M x y → ¬ Same Q a x y)
    (frozen : ∀ x y, M x y → Same Q c x y)
    (s : still_rot Q N) (n : ∀ x y, N x y → ¬ Same Q c x y) (e : X) :
    ∃ T z, still_rot Q T ∧ T e z ∧ Same Q a e z ∧ ¬ Same Q c e z := by
  obtain ⟨x,ex⟩ := s.1.1 e
  obtain ⟨y,xy⟩ := r.1.1 x
  obtain ⟨z,yz⟩ := r.1.1 y
  rcases still_visit sym d r m xy yz e with xe|ye|ze
  · exact ⟨N,x,s,ex,fun t rt => (xe _ rt).symm,n _ _ ex⟩
  · refine ⟨_,y,still_join sym s r,⟨x,ex,xy⟩,fun t rt => (ye _ rt).symm,?_⟩
    intro eq
    exact n _ _ ex fun t rt => (eq _ rt).trans (frozen _ _ xy t rt).symm
  refine ⟨_,z,still_join sym (still_join sym s r) r,⟨y,⟨x,ex,xy⟩,yz⟩,fun t rt => (ze _ rt).symm,?_⟩
  intro eq
  exact n _ _ ex fun t rt =>
    ((eq _ rt).trans (frozen _ _ yz t rt).symm).trans (frozen _ _ xy t rt).symm

theorem still_fixed (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j)
    (de : mt_st_dir Q e o) (r : still_rot Q M)
    (bad : ∀ t, Q e t → ∀ a b, mt_st_dir Q a b → (t=a ∨ t=b) →
      (∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j) →
      (∀ x y, M x y → Same Q a x y) → False) : False := by
  obtain ⟨x,ex⟩ := r.1.1 e
  obtain ⟨y,xy⟩ := r.1.1 x
  have miss (t : X) (et : Q e t) : ¬ Q x t ∧ ¬ Q y t := by
    obtain ⟨a,b,d,choice,m⟩ := cover t et
    have diff := still_distinct sym d r ((still_split sym d r).resolve_left (bad t et a b d choice m)) ex xy
    rcases choice with eq|eq
    · subst t
      exact ⟨fun h => diff.1 (mt_equal sym d (.inl ⟨et,h⟩)),
        fun h => diff.2.1 (mt_equal sym d (.inl ⟨et,h⟩))⟩
    subst t
    exact ⟨fun h => diff.1 (mt_equal sym d (.inr (.inl ⟨et,h⟩))),
      fun h => diff.2.1 (mt_equal sym d (.inr (.inl ⟨et,h⟩)))⟩
  have rx : Radial Q e x := .inr fun ⟨t,et,xt⟩ => (miss t et).1 xt
  have ry : Radial Q e y := .inr fun ⟨t,et,yt⟩ => (miss t et).2 yt
  have move := (still_split sym de r).resolve_left
    (fun hold => (miss e de.1).1 ((hold _ _ ex e (.inl rfl)).mp de.1))
  obtain ⟨u,v,w⟩ := still_distinct sym de r move ex xy
  have xo := (de.2.2.2.2.2.1 x rx).resolve_left fun p => u fun t _ => (p t).symm
  have yo := (de.2.2.2.2.2.1 y ry).resolve_left fun p => v fun t _ => (p t).symm
  exact w (fun t _ => (xo t).trans (yo t).symm)

theorem still_free (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j)
    (rotate : ∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j)
    (de : mt_st_dir Q e o) (ab : mt_st_dir Q a b) (fg : mt_st_dir Q f g)
    (p : X) (isolate : ∀ x, Same Q a p x → Same Q f p x → SameRow Q p x)
    (stop : ∀ T, still_rot Q T → (∀ x y, T x y → Same Q a x y) →
      (∀ x y, T x y → ¬ Same Q f x y) → False) : False := by
  obtain ⟨M,r,m⟩ := rotate
  apply still_fixed sym cover de r
  rintro _ _ c d cd _ ⟨N,s,n⟩ fixed
  obtain ⟨T,z,h,ez,read,diff⟩ := still_correct sym ab r m fixed s n p
  apply stop T h
  · exact (still_split sym ab h).resolve_right fun l => l _ _ ez read
  apply (still_split sym fg h).resolve_left
  intro q
  have eq := isolate z read (q _ _ ez)
  exact diff (fun t _ => eq t)

theorem still_rotation (sym : ∀ x y, Q x y → Q y x) (de : mt_st_dir Q e o)
    (m : pmx_map Q M) (eo : M e o) (oe : M o e)
    (d : Bridge Q Q D) (et : D e t) (ot : Q o t)
    (h : Bridge Q Q H) (ea : H e a) (ob : H o b) :
    ∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j := by
  obtain ⟨c,tc⟩ := h.left t
  obtain ⟨v,ov⟩ := d.left o
  obtain ⟨w,vw⟩ := h.left v
  have k := rr_compose d h
  have ec : Chain D H e c := ⟨t,et,tc⟩
  have ow : Chain D H o w := ⟨v,ov,vw⟩
  have bc := (h.edge ob tc).mp ot
  exact still_product sym (mt_st_bridge de h ea ob) (pmx_push h m)
    ⟨e,o,ea,ob,eo⟩ ⟨o,e,ob,ea,oe⟩ (pmx_push k m)
    ⟨e,o,ec,ow,eo⟩ ⟨o,e,ow,ec,oe⟩ (sym _ _ bc)
    (fun wb => (mt_st_bridge de k ec ow).2.2.2.2.1 ⟨b,sym _ _ bc,wb⟩)

end

/-! ## ReturnStillCount -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {M N : X → X → Prop}
variable {T U : X → X → Prop}
variable {g : X}

theorem still_route (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : still_rot Q M)
    (move : ∀ x y, M x y → ¬ Same Q a x y)
    (keep : ∀ x y, M x y → Same Q f x y) (x t : X) :
    ∃ T z, pmx_map Q T ∧ T x z ∧ Same Q a z t ∧ Same Q f x z := by
  obtain ⟨y,xy⟩ := r.1.1 x
  obtain ⟨z,yz⟩ := r.1.1 y
  rcases still_visit sym d r move xy yz t with h|h|h
  · exact ⟨Eq,x,⟨fun v => ⟨v,rfl⟩,fun v => ⟨v,rfl⟩,by
      rintro _ _ _ _ _ _ rfl rfl
      exact fun h => h⟩,rfl,h,fun _ _ => Iff.rfl⟩
  · exact ⟨M,y,r.1,xy,h,keep _ _ xy⟩
  exact ⟨_,z,(still_join sym r r).1,⟨y,xy,yz⟩,h,
    fun t rt => (keep _ _ xy _ rt).trans (keep _ _ yz t rt)⟩

/-- Transport the isolated row forward to any two requested readings.
Only these two ternary comparisons need to reflect. -/
theorem still_single (sym : ∀ x y, Q x y → Q y x)
    (de : mt_st_dir Q e o) (fg : mt_st_dir Q f g)
    (p : X) (iso : ∀ x, Same Q e p x → Same Q f p x → SameRow Q p x)
    (r : still_rot Q M) (move : ∀ x y, M x y → ¬ Same Q e x y)
    (keep : ∀ x y, M x y → Same Q f x y)
    (s : still_rot Q N) (swing : ∀ x y, N x y → ¬ Same Q f x y)
    (hold : ∀ x y, N x y → Same Q e x y)
    {i j : X} (ei : Same Q e i j) (fi : Same Q f i j) : SameRow Q i j := by
  obtain ⟨T,z,t,pz,zi,_⟩ := still_route sym de r move keep p i
  obtain ⟨U,w,u,zw,wi,ze⟩ := still_route sym fg s swing hold z i
  have k := pmx_join t u
  have pw : Chain T U p w := ⟨z,pz,zw⟩
  have ew : Same Q e w i := fun l rl => (ze l rl).symm.trans (zi l rl)
  obtain ⟨a,ai⟩ := k.2.1 i
  obtain ⟨b,bj⟩ := k.2.1 j
  have pa := iso a ((still_compare sym de k pw ai).mpr ew) ((still_compare sym fg k pw ai).mpr wi)
  have pb := iso b ((still_compare sym de k pw bj).mpr (fun l rl => (ew l rl).trans (ei l rl)))
    ((still_compare sym fg k pw bj).mpr (fun l rl => (wi l rl).trans (fi l rl)))
  exact pmx_row sym k ai bj (fun i => (pa i).symm.trans (pb i))

theorem still_change (sym : ∀ x y, Q x y → Q y x)
    (de : mt_st_dir Q e o) (fg : mt_st_dir Q f g)
    (p : X) (iso : ∀ x, Same Q e p x → Same Q f p x → SameRow Q p x)
    (r : still_rot Q M) (move : ∀ x y, M x y → ¬ Same Q e x y)
    (keep : ∀ x y, M x y → Same Q f x y)
    (s : still_rot Q N) (swing : ∀ x y, N x y → ¬ Same Q f x y)
    (hold : ∀ x y, N x y → Same Q e x y)
    (et : Q e t) (m : ∀ x y, M x y → (Q x t ↔ Q y t))
    (n : ∀ x y, N x y → (Q x t ↔ Q y t)) : False := by
  obtain ⟨u,eu⟩ := r.1.1 e
  obtain ⟨v,uv⟩ := r.1.1 u
  have visit : ∃ w, Same Q e w o ∧ Q w t := by
    rcases still_visit sym de r move eu uv o with h|h|h
    · exact ⟨e,h,et⟩
    · exact ⟨u,h,(m _ _ eu).mp et⟩
    exact ⟨v,h,(m _ _ uv).mp ((m _ _ eu).mp et)⟩
  obtain ⟨w,wo,wt⟩ := visit
  obtain ⟨x,wx⟩ := s.1.1 w
  obtain ⟨y,xy⟩ := s.1.1 x
  have no {z : X} (zt : Q z t) (a : Same Q e z o) (b : Same Q f z o) :=
    de.2.2.2.2.1 ⟨t,et,(still_single sym de fg p iso r move keep s swing hold a b t).mp zt⟩
  have xo : Same Q e x o := fun i hi => (hold w x wx i hi).symm.trans (wo i hi)
  have yo : Same Q e y o := fun i hi => (hold x y xy i hi).symm.trans (xo i hi)
  rcases still_visit sym fg s swing wx xy o with h|h|h
  · exact no wt wo h
  · exact no ((n _ _ wx).mp wt) xo h
  exact no ((n _ _ xy).mp ((n _ _ wx).mp wt)) yo h

theorem still_contact (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j)
    (de : mt_st_dir Q e o) (r : still_rot Q M)
    (bad : ∀ t, Q e t → (∀ x y, M x y → (Q x t ↔ Q y t)) → False) : False := by
  apply still_fixed sym cover de r
  intro t et a b d p _ m
  apply bad t et
  intro x y xy
  exact m x y xy t (p.elim (fun eq => .inl eq.symm)
    (fun eq => eq.symm ▸ (show Radial Q a b from .inr d.2.2.2.2.1)))

theorem still_const (sym : ∀ x y, Q x y → Q y x)
    (ab : mt_st_dir Q a b) (p : t=a ∨ t=b)
    (r : still_rot Q M) (xy : M x y) (yz : M y z)
    (both : (Q x t ∧ Q y t) ∨ (Q x t ∧ Q z t) ∨ (Q y t ∧ Q z t)) :
    ∀ i j, M i j → (Q i t ↔ Q j t) := by
  have eq {c d : X} (h : Q c t ∧ Q d t) : Same Q a c d := by
    rcases p with rfl|rfl
    · exact mt_equal sym ab (.inl h)
    exact mt_equal sym ab (.inr (.inl h))
  rcases still_split sym ab r with m|w
  · intro i j ij
    apply m i j ij t
    rcases p with rfl|rfl
    · exact .inl rfl
    exact .inr ab.2.2.2.2.1
  obtain ⟨a1,a2,a3⟩ := still_distinct sym ab r w xy yz
  exact (both.elim (fun h => a1 (eq h))
    (fun k => k.elim (fun h => a2 (eq h)) (fun h => a3 (eq h)))).elim

theorem still_count (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j)
    (de : mt_st_dir Q e o) (fg : mt_st_dir Q f g)
    (p : X) (iso : ∀ x, Same Q e p x → Same Q f p x → SameRow Q p x)
    (r : still_rot Q M) (move : ∀ x y, M x y → ¬ Same Q e x y)
    (keep : ∀ x y, M x y → Same Q f x y)
    (s : still_rot Q N) (swing : ∀ x y, N x y → ¬ Same Q f x y)
    (hold : ∀ x y, N x y → Same Q e x y) : False := by
  obtain ⟨x,ex⟩ := s.1.1 e
  obtain ⟨x',xx⟩ := s.1.1 x
  obtain ⟨y,xy⟩ := r.1.1 x
  obtain ⟨z,yz⟩ := r.1.1 y
  have all (t : X) (et : Q e t) :
      SameRow Q t e ∨ SameRow Q t x ∨ SameRow Q t x' := by
    have a := rb_shift_meet sym (sym _ _ et) de.1
    have b : Same Q e t x := fun j h => (a j h).trans (hold _ _ ex j h)
    have c : Same Q e t x' := fun j h => (b j h).trans (hold _ _ xx j h)
    rcases still_visit sym fg s swing ex xx t with h|h|h
    · exact .inl (still_single sym de fg p iso r move keep s swing hold a (fun j hj => (h j hj).symm))
    · exact .inr (.inl (still_single sym de fg p iso r move keep s swing hold b (fun j hj => (h j hj).symm)))
    exact .inr (.inr (still_single sym de fg p iso r move keep s swing hold c (fun j hj => (h j hj).symm)))
  have forbid {t : X} (et : Q e t) (frozen : ∀ i j, M i j → (Q i t ↔ Q j t)) (xt : Q x t) : False := by
    obtain ⟨a,b,d,pairing,_⟩ := cover t et
    exact still_change sym de fg p iso r move keep s swing hold et frozen
      (still_const sym d pairing s ex xx (.inl ⟨et,xt⟩))
  have sep {t : X} (et : Q e t) :
      ¬ ((Q x t ∧ Q y t) ∨ (Q x t ∧ Q z t) ∨ (Q y t ∧ Q z t)) := by
    intro pair
    obtain ⟨a,b,d,pairing,_⟩ := cover t et
    have fixed := still_const sym d pairing r xy yz pair
    exact forbid et fixed (pair.elim And.left fun h =>
      h.elim And.left (fun v => (fixed _ _ xy).mpr v.1))
  apply still_contact sym cover de r
  intro t et frozen
  apply still_contact sym cover de (still_join sym s r)
  intro u eu fixed
  apply still_contact sym cover de (still_join sym (still_join sym s r) r)
  intro v ev stop
  have yu := (fixed e y ⟨x,ex,xy⟩).mp eu
  have zv := (stop e z ⟨y,⟨x,ex,xy⟩,yz⟩).mp ev
  have xe := (hold _ _ ex e (.inl rfl)).mp de.1
  have go {i j k : X} (same : SameRow Q i j) (ki : Q k i) : Q k j :=
    sym _ _ ((same _).mp (sym _ _ ki))
  have neT : ¬ SameRow Q t e := fun h => forbid et frozen (go (fun j => (h j).symm) xe)
  have neU : ¬ SameRow Q u e := fun h => sep de.1 (.inl ⟨xe,go h yu⟩)
  have neV : ¬ SameRow Q v e := fun h => sep de.1 (.inr (.inl ⟨xe,go h zv⟩))
  have lift {i j k : X} (ik : SameRow Q i k) (jk : SameRow Q j k) : SameRow Q i j :=
    fun w => (ik w).trans (jk w).symm
  have offU : ¬ SameRow Q u t := fun h =>
    forbid et frozen ((frozen _ _ xy).mpr (go h yu))
  have offV : ¬ SameRow Q v t := fun h =>
    forbid et frozen ((frozen _ _ xy).mpr ((frozen _ _ yz).mpr (go h zv)))
  have clash : ¬ SameRow Q v u := fun h => sep eu (.inr (.inr ⟨yu,go h zv⟩))
  have a := (all u eu).resolve_left neU
  have b := (all v ev).resolve_left neV
  rcases (all t et).resolve_left neT with h|h
  · exact clash (lift (b.resolve_left (fun i => offV (lift i h))) (a.resolve_left (fun i => offU (lift i h))))
  exact clash (lift (b.resolve_right (fun i => offV (lift i h))) (a.resolve_right (fun i => offU (lift i h))))

end

/-! ## ReturnLocalCover -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {G H P : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- The isolating column has to lie along the reference direction, in
negative form. A quiet detour would otherwise make that column quiet
with itself and transfer the same failure of contact back to e. -/
theorem lc_column (sym : ∀ x y, Q x y → Q y x)
    (turn : ∀ x, ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (pos : ∃ t, Radial Q e t ∧ Q e t) (quiet : sx_quiet Q e f)
    (pin : ∀ z, S z → Q z k → z=e)
    (one : ∀ y, sx_quiet Q e y → ¬¬ S y)
    (two : ∀ y z, sx_quiet Q e y → sx_quiet Q y z → ¬¬ S z) : ¬¬ Aligned Q e k := by
  intro off
  obtain ⟨t,rt,et⟩ := pos
  have fk : sx_quiet Q f k := by
    intro z rz kz
    have ez := lc_along sym axes turn (show Aligned Q f z from ⟨z,rz,fun _ => Iff.rfl⟩) quiet
    apply one z ez
    intro sz
    exact (show sx_quiet Q e e from pin z sz (sym _ _ kz) ▸ ez) t rt et
  have kk : sx_quiet Q k k := by
    intro z rz kz
    have al : Aligned Q k z := ⟨z,rz,fun _ => Iff.rfl⟩
    apply two f z quiet (lc_along sym axes turn al fk)
    intro sz
    exact off (pin z sz (sym _ _ kz) ▸ total_aligned_flip al)
  apply turn k
  rintro ⟨a,_,d,ka,ea⟩
  have aa := rr_quiet d ka ka kk
  have ae := lc_along sym axes turn (total_aligned_flip ea) aa
  exact lc_along sym axes turn (total_aligned_flip ea) (lc_reverse sym axes turn ae) t rt et

/-- Any point incident to e but off its axis would have to be quiet
with no direction. Every point has a quiet direction by transport. -/
theorem lc_incident (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (quiet : sx_quiet Q e f)
    (pin : ∀ z, S z → Q z k → z=e)
    (two : ∀ y z, sx_quiet Q e y → sx_quiet Q y z → ¬¬ S z)
    (ek : Aligned Q e k) (be : Q b e) (off : ¬ Aligned Q e b) : False := by
  have dis (y : X) (ey : sx_quiet Q e y) (by' : sx_quiet Q b y) : False := by
    obtain ⟨_,_,p,v⟩ := ex_cover_axis axes ek
    obtain ⟨z,bz⟩ := p.2.1.1 b
    have zk := sym _ _ ((p.2.2 v bz).mp (sym _ _ be))
    have al := p.2.1.aligned bz
    apply two y z ey (lc_along sym axes turn al (lc_reverse sym axes turn by'))
    intro sz
    exact off (pin z sz zk ▸ total_aligned_flip al)
  apply turn b
  rintro ⟨a,_,d,ba,ea⟩
  obtain ⟨z,zf⟩ := d.right f
  have fa := lc_along sym axes turn ea (lc_reverse sym axes turn quiet)
  have bz := rr_quiet d.flip ba zf (lc_reverse sym axes turn fa)
  apply dis z _ bz
  intro t rt zt
  obtain ⟨H,_,m,u⟩ := axes _ rt
  have p := rb_shift_back m
  have v : Reverse H t e := u
  obtain ⟨w,zw⟩ := p.2.1.1 z
  have we := sym _ _ ((p.2.2 v zw).mp (sym _ _ zt))
  exact lc_common sym step turn axes quiet off we
    (lc_along sym axes turn (p.2.1.aligned zw) bz) dis

/-- The two-step pin already contradicts full axial coverage. The
contradiction uses turns only under double negation. -/
theorem lc_positive (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (quiet : sx_quiet Q e f)
    (pos : ∃ t, Radial Q e t ∧ Q e t)
    (pin : ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=e) : False := by
  obtain ⟨t,rt,et⟩ := pos
  have live (x : X) : ¬ Origin Q x := by
    intro z
    apply turn x
    rintro ⟨_,_,d,xa,ea⟩
    obtain ⟨_,_,m,u⟩ := ex_cover_axis axes ea
    exact ex_live_e sym step ((sc_origin m u).mpr ((d.origin xa).mp z))
  have two (y z) (ey : sx_quiet Q e y) (yz : sx_quiet Q y z) :
      ¬¬ sx_next Q (sx_quiet Q e) z := fun no => no ⟨y,live y,ey,yz⟩
  have one (y) (ey : sx_quiet Q e y) : ¬¬ sx_next Q (sx_quiet Q e) y := by
    intro no
    have off : ¬ Aligned Q e y := fun a =>
      lc_along sym axes turn (total_aligned_flip a) ey t rt et
    have yt := lc_along sym axes turn
      (show Aligned Q e t from ⟨t,rt,fun _ => Iff.rfl⟩) (lc_reverse sym axes turn ey)
    apply lc_common sym step turn axes ey off (sym _ _ et) yt
    intro z ez yz
    exact two z y ez (lc_reverse sym axes turn yz) no
  apply lc_column sym turn axes ⟨_,rt,et⟩ quiet pin one two
  intro ek
  have apart : ¬ Aligned Q e f :=
    fun ef => lc_along sym axes turn (total_aligned_flip ef) quiet t rt et
  apply apart
  refine ⟨f,.inr ?_,fun _ => Iff.rfl⟩
  rintro ⟨b,eb,fb⟩
  apply lc_incident sym step turn axes quiet pin two ek (sym _ _ eb)
  intro al
  exact lc_along sym axes turn al (lc_reverse sym axes turn quiet) f (.inl rfl) (sym _ _ fb)

/-- If e was its own exception the occupied radial probe t cannot be
e. Retargeting at t places the pin back at the reference. -/
theorem lc_no_cover (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (pos : ∃ G u, sc_pair Q G G ∧ G e u ∧ Q e u)
    (quiet : sx_quiet Q e f) (axis : pj_axis Q e o)
    (pins : ∀ a, Radial Q e a → a=o ∨ ∃ k, Q a k ∧
      ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=a) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a := by
  intro axes
  have turn := lc_weak sym axes loc
  obtain ⟨_,_,m,v,eu⟩ := pos
  obtain ⟨t,rt,row⟩ := m.1.aligned v
  have et := sym _ _ ((row e).mpr (sym _ _ eu))
  rcases pins e (.inl rfl) with eq|⟨_,_,pin⟩
  · subst o
    have no : ¬ Q e e := fun ee =>
      ((ex_contact_of sym step quiet).2 _ _ step.2.1).mp ee e (.inl rfl) ee
    have ne : t≠e := fun h => no (h ▸ et)
    obtain ⟨⟨_,_,p,move⟩,unique⟩ := (axis t rt).resolve_left ne
    obtain ⟨_,_,pin⟩ := (pins _ rt).resolve_left ne
    obtain ⟨_,_,moved⟩ := cf_retarget sym step p move unique
    have same (x : X) : Aligned Q e x ↔ Aligned Q t x :=
      ⟨fun h => total_aligned_flip ((p.1.2.2 move x).mp (total_aligned_flip h)),
       fun h => total_aligned_flip ((p.1.2.2 move x).mpr (total_aligned_flip h))⟩
    have tt (x : X) : ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q t y := by
      intro bad
      apply turn x
      rintro ⟨a,D,d,xa,ea⟩
      exact bad ⟨a,D,d,xa,(same a).mp ea⟩
    have aa (x) (r : Radial Q t x) : ∃ P R, sc_pair Q P R ∧ P t x := by
      obtain ⟨_,_,h,ex⟩ := ex_cover_axis axes ((same x).mpr ⟨_,r,fun _ => Iff.rfl⟩)
      exact ⟨_,_,sc_join (rb_shift_back p) h,e,move,ex⟩
    have te : Aligned Q t e := total_aligned_flip ⟨_,rt,fun _ => Iff.rfl⟩
    have qt := lc_reverse sym axes turn
      (lc_along sym axes turn (total_aligned_flip te) (lc_reverse sym axes turn quiet))
    have re : Radial Q t e := .inr (fun ⟨z,tz,ez⟩ =>
      (rt.resolve_left (fun h => ne h.symm)) ⟨z,ez,tz⟩)
    apply lc_positive sym moved tt aa qt ⟨_,re,sym _ _ et⟩ (k:=_)
    rintro z ⟨y,ny,ty,yz⟩ zk
    exact pin z ⟨y,ny,lc_reverse sym axes turn
      (lc_along sym axes turn te (lc_reverse sym axes turn ty)),yz⟩ zk
  exact lc_positive sym step turn axes quiet ⟨_,rt,et⟩ pin

end

/-! ## ReturnLocalOrigin -/
section
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A H J T U : X → X → Prop}

/-- The stationary case needs turns only for contacts with e. -/
theorem lc_stationary (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o)
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (fixed : rb_still Q e) : Origin Q o := by
  obtain ⟨_,_,q,_,_,test⟩ := trial
  have ne := ex_live_e sym step
  have neq := mt_ne step free
  have axis (x : X) (r : Radial Q e x) : x=e ∨ x=o := by
    rcases co_axis test _ r with eq|⟨⟨_,_,p,ex⟩,_⟩
    · exact .inr eq
    have same := fixed _ _ p _ ex
    exact .inl (r.resolve_right fun h => ne fun t et => h ⟨t,et,(same _).mp et⟩).symm
  have contact := (ex_contact_of sym step q).2
  have no : ¬ Q o e := fun oe => (contact o e step.2.1).mp oe o (.inr miss) (sym _ _ oe)
  obtain ⟨t,r,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have te := (axis _ r).resolve_right fun h => no (h ▸ sym _ _ et)
  have ee : Q e e := te ▸ et
  obtain ⟨y,ey⟩ := step.1.total e
  have ry : Radial Q e y := by
    right
    rintro ⟨k,ek,yk⟩
    have same := (step.1.compare (fun h => h e (sym _ _ ek)) step.2.1 ey).mpr (rb_shift_meet sym ek yk)
    exact miss ⟨k,ek,(same k (.inl rfl)).mpr ek⟩
  have yo := (axis _ ry).resolve_left fun eq => free (eq ▸ ey)
  subst y
  have oo := (contact e o ey).mp ee o (.inr miss)
  have one (x : X) (xe : Q x e) : ∃ D, Bridge Q Q D ∧ D x e := by
    obtain ⟨a,D,d,xa,ea,away⟩ := loc x xe
    exact ⟨D,d,((axis a (co_radial (co_axis test) neq ea)).resolve_right away) ▸ xa⟩
  have two (x z : X) (ez : Q e z) (xz : Q x z) : ∃ D, Bridge Q Q D ∧ D x e := by
    obtain ⟨D,d,ze⟩ := one _ (sym _ _ ez)
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨T,m,ue⟩ := one u ((d.edge xu ze).mp xz)
    exact ⟨_,rr_compose d m,u,xu,ue⟩
  have only (x : X) (off : ¬ Q x x) : x=o := by
    refine (axis x (.inr ?_)).resolve_left (fun eq => off (eq.symm ▸ ee))
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    exact off ((d.edge xe xe).mpr ee)
  intro x ox
  have rx : Radial Q e x := by
    right
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    obtain ⟨b,ob⟩ := d.left o
    have bo := only b (fun loop => oo ((d.edge ob ob).mpr loop))
    exact no (bo ▸ (d.edge ob xe).mp ox)
  exact (axis x rx).elim (fun eq => no (eq ▸ ox)) (fun eq => oo (eq ▸ ox))

/-- Test a label against any occupied direction already turned to
the reference. A positive answer transports a turn back. -/
theorem lc_detect (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (src : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ ∃ H J, sc_pair Q H J ∧ H e a)
    (axis : pj_axis Q e o) (zero : Origin Q o) (d : Bridge Q Q D) (xa : D x a)
    (m : sc_pair Q H J) (ea : H e a) (y : X) :
    (∃ b U, Bridge Q Q U ∧ U y b ∧ Aligned Q e b) ∨ sx_quiet Q x y := by
  obtain ⟨w,yw⟩ := d.left y
  rcases mt_decide sym step (f:=o) (fun t _ => zero t) w with ⟨t,rt,wt⟩|silent
  · obtain ⟨⟨_,_,p,et⟩,_⟩ := (axis _ rt).resolve_left (fun eq => zero w (eq ▸ sym _ _ wt))
    obtain ⟨b,U,u,wb,eb⟩ := lc_touch sym src p et wt
    exact .inl ⟨_,_,rr_compose d u,⟨w,yw,wb⟩,eb⟩
  right
  apply rr_quiet d.flip xa yw
  intro t rt wt
  obtain ⟨v,rv,row⟩ := total_aligned_flip ((m.1.2.2 ea t).mpr
    (total_aligned_flip ⟨_,rt,fun _ => Iff.rfl⟩))
  exact silent _ rv (sym _ _ ((row w).mpr (sym _ _ wt)))

/-- Reverse the silence between the reference and the given
transverse direction without any global turn. -/
theorem lc_transverse (sym : ∀ x y, Q x y → Q y x)
    (axis : pj_axis Q e o) (zero : Origin Q o)
    (quiet : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e) :
    sx_quiet Q f e := by
  intro t rt et
  obtain ⟨a,ta,_,ra⟩ := d.ray fe rt
  obtain ⟨b,eb⟩ := d.left e
  obtain ⟨⟨_,_,m,ea⟩,_⟩ := (axis a ra).resolve_left
    (fun eq => zero b (eq ▸ (d.edge ta eb).mp (sym _ _ et)))
  have u := ir_pair d.flip m
  have ft : ir_push (fun x y => D y x) _ f t := ⟨e,a,fe,ta,ea⟩
  obtain ⟨v,ve⟩ := u.2.1.2.1 e
  obtain ⟨r,rr,row⟩ := total_aligned_flip (u.2.1.aligned ve)
  exact quiet _ rr (sym _ _ ((row f).mpr (((sc_swap sym u).2.2 ve ft).mpr et)))

/-- Silence at f and at a probe isolating e is possible only at
the empty row. Parallelism transfers both readings to the image. -/
theorem lc_silent (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (zero : Origin Q o) (nf : ¬ Origin Q f) (quiet : sx_quiet Q e f)
    (back : sx_quiet Q f e) (ek : Q e k)
    (pin : ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=e)
    (fy : sx_quiet Q f y) (ky : sx_quiet Q k y) : Origin Q y := by
  obtain ⟨u,yu⟩ := step.1.total y
  have test {b} (nb : ¬ Origin Q b) (by' : sx_quiet Q b y) : Same Q b u e :=
    (step.1.compare nb yu step.2.1).mp
      (fun t rt => ⟨fun h => (by' _ rt h).elim,fun h => (zero _ h).elim⟩)
  have fu : sx_quiet Q f u := fun t rt h => back t rt ((test nf fy t rt).mp h)
  have uk := (test (fun z => z e (sym _ _ ek)) ky k (.inl rfl)).mpr ek
  have ue := pin u ⟨f,nf,quiet,fu⟩ uk
  subst u
  have row : SameRow Q y o :=
    dc_parallel_row sym (parallel_reverse step.1) yu step.2.1 (fun _ => Iff.rfl)
  exact fun t h => zero t ((row _).mp h)

/-- A turn at each contact with the reference suffices. One
transverse direction and the probe isolating the reference detect
every occupied label, including every displaced contact. -/
theorem lc_turns (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (zero : Origin Q o)
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D ∧
      ∀ a, Radial Q e a → a=o ∨ ∃ k, Q a k ∧ ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=a) :
    e≠o ∧ Origin Q o ∧ co_turns Q e o := by
  obtain ⟨f,D,q,d,fe,t,pins⟩ := trial
  have ne : e≠o := fun eq => ex_live_e sym step (eq.symm ▸ zero)
  refine ⟨ne,zero,?_,f,D,q,d,fe,t⟩
  have axis := co_axis t
  have src (x : X) (xe : Q x e) :
      ∃ a D, Bridge Q Q D ∧ D x a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨a,A,r,xa,ea⟩ := loc _ xe
    have away : a≠o := fun eq => (r.origin xa).mpr (eq.symm ▸ zero) e xe
    exact ⟨a,A,r,xa,((axis a (co_radial axis ne ea)).resolve_left away).1⟩
  obtain ⟨k,ek,pin⟩ := (pins _ (.inl rfl)).resolve_left ne
  obtain ⟨a,A,b,ka,_,_,m,ea⟩ := src k (sym _ _ ek)
  have back := lc_transverse sym axis zero q d fe
  have nf : ¬ Origin Q f := fun z => ex_live_e sym step ((d.origin fe).mp z)
  intro y
  rcases lc_detect sym step src axis zero d fe (sc_refl Q) rfl y with yes|fy
  · exact yes
  rcases lc_detect sym step src axis zero b ka m ea y with yes|ky
  · exact yes
  have oy := lc_silent sym step zero nf q back ek pin fy ky
  obtain ⟨u,yu⟩ := d.left y
  exact ⟨u,D,d,yu,u,zero_axis ((d.origin yu).mp oy),fun _ => Iff.rfl⟩

end

/-! ## ReturnLocalAway -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {G H P T U : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}
variable {g : X}

/-- Only contacts with the reference must have readable directions.
At least one such direction is stationary for any ternary rotation. -/
theorem aw_fixed (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, mt_st_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j)
    (de : mt_st_dir Q e o) (r : mt_st_rot Q M)
    (bad : ∀ t, Q e t → ∀ a b, mt_st_dir Q a b → (t=a ∨ t=b) →
      (∃ T, mt_st_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j) →
      (∀ x y, M x y → Same Q a x y) → False) : False := by
  obtain ⟨x,ex⟩ := r.1.total e
  obtain ⟨y,xy⟩ := r.1.total x
  have miss (t : X) (et : Q e t) : ¬ Q x t ∧ ¬ Q y t := by
    obtain ⟨a,b,d,choice,m⟩ := cover t et
    have diff := mt_distinct sym d r ((mt_split sym d r).resolve_left (bad t et a b d choice m)) ex xy
    rcases choice with eq|eq
    · subst t
      exact ⟨fun h => diff.1 (mt_equal sym d (.inl ⟨et,h⟩)),
        fun h => diff.2.1 (mt_equal sym d (.inl ⟨et,h⟩))⟩
    subst t
    exact ⟨fun h => diff.1 (mt_equal sym d (.inr (.inl ⟨et,h⟩))),
      fun h => diff.2.1 (mt_equal sym d (.inr (.inl ⟨et,h⟩)))⟩
  have rx : Radial Q e x := .inr fun ⟨t,et,xt⟩ => (miss t et).1 xt
  have ry : Radial Q e y := .inr fun ⟨t,et,yt⟩ => (miss t et).2 yt
  have move := (mt_split sym de r).resolve_left
    (fun hold => (miss e de.1).1 ((hold _ _ ex e (.inl rfl)).mp de.1))
  obtain ⟨u,v,w⟩ := mt_distinct sym de r move ex xy
  have xo := (de.2.2.2.2.2.1 x rx).resolve_left fun p => u fun t _ => (p t).symm
  have yo := (de.2.2.2.2.2.1 y ry).resolve_left fun p => v fun t _ => (p t).symm
  exact w (fun t _ => (xo t).trans (yo t).symm)

/-- If two readings isolate the reference then one direction may
be cycled with the other held fixed. Only elimination into False is
needed, so the proof never assumes a way to search all directions. -/
theorem aw_free (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, mt_st_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j)
    (rotate : ∃ T, mt_st_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j)
    (de : mt_st_dir Q e o) (ab : mt_st_dir Q a b) (fg : mt_st_dir Q f g)
    (isolate : ∀ x, Same Q a e x → Same Q f e x → x=e)
    (stop : ∀ T, mt_st_rot Q T → (∀ x y, T x y → Same Q a x y) →
      (∀ x y, T x y → ¬ Same Q f x y) → False) : False := by
  obtain ⟨M,r,m⟩ := rotate
  apply aw_fixed sym cover de r
  rintro _ _ c d cd _ ⟨N,s,n⟩ fixed
  obtain ⟨T,z,h,ez,read,diff⟩ := mt_correct sym ab r m fixed s n e
  apply stop T h
  · exact (mt_split sym ab h).resolve_right fun l => l _ _ ez read
  apply (mt_split sym fg h).resolve_left
  intro q
  have eq := isolate z read (q _ _ ez)
  subst z
  exact diff (fun _ _ => Iff.rfl)

/-- An occupied column cannot be fixed by both independent motions.
From e these motions reach the two readings of the exceptional point. -/
theorem aw_change (sym : ∀ x y, Q x y → Q y x)
    (de : mt_st_dir Q e o) (fg : mt_st_dir Q f g)
    (iso : ∀ x, Same Q e e x → Same Q f e x → x=e)
    (r : mt_st_rot Q M) (move : ∀ x y, M x y → ¬ Same Q e x y)
    (keep : ∀ x y, M x y → Same Q f x y)
    (s : mt_st_rot Q N) (swing : ∀ x y, N x y → ¬ Same Q f x y)
    (hold : ∀ x y, N x y → Same Q e x y)
    (et : Q e t) (m : ∀ x y, M x y → (Q x t ↔ Q y t))
    (n : ∀ x y, N x y → (Q x t ↔ Q y t)) : False := by
  obtain ⟨u,eu⟩ := r.1.total e
  obtain ⟨v,uv⟩ := r.1.total u
  have visit : ∃ w, Same Q e w o ∧ Q w t := by
    rcases mt_visit sym de r move eu uv o with h|h|h
    · exact ⟨e,h,et⟩
    · exact ⟨u,h,(m _ _ eu).mp et⟩
    exact ⟨v,h,(m _ _ uv).mp ((m _ _ eu).mp et)⟩
  obtain ⟨w,wo,wt⟩ := visit
  obtain ⟨x,wx⟩ := s.1.total w
  obtain ⟨y,xy⟩ := s.1.total x
  have no {z : X} (zt : Q z t) (a : Same Q e z o) (b : Same Q f z o) :=
    de.2.2.2.2.1 ⟨t,et,(mt_single sym de fg iso r move keep s swing hold a b t).mp zt⟩
  have xo : Same Q e x o := fun i hi => (hold w x wx i hi).symm.trans (wo i hi)
  have yo : Same Q e y o := fun i hi => (hold x y xy i hi).symm.trans (xo i hi)
  rcases mt_visit sym fg s swing wx xy o with h|h|h
  · exact no wt wo h
  · exact no ((n _ _ wx).mp wt) xo h
  exact no ((n _ _ xy).mp ((n _ _ wx).mp wt)) yo h

/-- A fixed direction meets some contact of the reference. -/
theorem aw_contact (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, mt_st_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j)
    (de : mt_st_dir Q e o) (r : mt_st_rot Q M)
    (bad : ∀ t, Q e t → (∀ x y, M x y → (Q x t ↔ Q y t)) → False) : False := by
  apply aw_fixed sym cover de r
  intro t et a b d p _ m
  apply bad t et
  intro x y xy
  exact m x y xy t (p.elim (fun eq => .inl eq.symm)
    (fun eq => eq.symm ▸ (show Radial Q a b from .inr d.2.2.2.2.1)))

theorem aw_const (sym : ∀ x y, Q x y → Q y x)
    (ab : mt_st_dir Q a b) (p : t=a ∨ t=b)
    (r : mt_st_rot Q M) (xy : M x y) (yz : M y z)
    (both : (Q x t ∧ Q y t) ∨ (Q x t ∧ Q z t) ∨ (Q y t ∧ Q z t)) :
    ∀ i j, M i j → (Q i t ↔ Q j t) := by
  have eq {c d : X} (h : Q c t ∧ Q d t) : Same Q a c d := by
    rcases p with rfl|rfl
    · exact mt_equal sym ab (.inl h)
    exact mt_equal sym ab (.inr (.inl h))
  rcases mt_split sym ab r with m|w
  · intro i j ij
    apply m i j ij t
    rcases p with rfl|rfl
    · exact .inl rfl
    exact .inr ab.2.2.2.2.1
  obtain ⟨a1,a2,a3⟩ := mt_distinct sym ab r w xy yz
  exact (both.elim (fun h => a1 (eq h))
    (fun k => k.elim (fun h => a2 (eq h)) (fun h => a3 (eq h)))).elim

/-- Three cells on the positive row cannot carry the four fixed
columns demanded by the two independent rotations and their products. -/
theorem aw_count (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, mt_st_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j)
    (de : mt_st_dir Q e o) (fg : mt_st_dir Q f g)
    (iso : ∀ x, Same Q e e x → Same Q f e x → x=e)
    (r : mt_st_rot Q M) (move : ∀ x y, M x y → ¬ Same Q e x y)
    (keep : ∀ x y, M x y → Same Q f x y)
    (s : mt_st_rot Q N) (swing : ∀ x y, N x y → ¬ Same Q f x y)
    (hold : ∀ x y, N x y → Same Q e x y) : False := by
  obtain ⟨x,ex⟩ := s.1.total e
  obtain ⟨x',xx⟩ := s.1.total x
  obtain ⟨y,xy⟩ := r.1.total x
  obtain ⟨z,yz⟩ := r.1.total y
  have all (t : X) (et : Q e t) :
      SameRow Q t e ∨ SameRow Q t x ∨ SameRow Q t x' := by
    have a := rb_shift_meet sym (sym _ _ et) de.1
    have b : Same Q e t x := fun j h => (a j h).trans (hold _ _ ex j h)
    have c : Same Q e t x' := fun j h => (b j h).trans (hold _ _ xx j h)
    rcases mt_visit sym fg s swing ex xx t with h|h|h
    · exact .inl (mt_single sym de fg iso r move keep s swing hold a (fun j hj => (h j hj).symm))
    · exact .inr (.inl (mt_single sym de fg iso r move keep s swing hold b (fun j hj => (h j hj).symm)))
    exact .inr (.inr (mt_single sym de fg iso r move keep s swing hold c (fun j hj => (h j hj).symm)))
  have forbid {t : X} (et : Q e t) (frozen : ∀ i j, M i j → (Q i t ↔ Q j t)) (xt : Q x t) : False := by
    obtain ⟨a,b,d,p,_⟩ := cover t et
    exact aw_change sym de fg iso r move keep s swing hold et frozen
      (aw_const sym d p s ex xx (.inl ⟨et,xt⟩))
  have sep {t : X} (et : Q e t) :
      ¬ ((Q x t ∧ Q y t) ∨ (Q x t ∧ Q z t) ∨ (Q y t ∧ Q z t)) := by
    intro pair
    obtain ⟨a,b,d,p,_⟩ := cover t et
    have fixed := aw_const sym d p r xy yz pair
    exact forbid et fixed (pair.elim And.left fun h =>
      h.elim And.left (fun v => (fixed _ _ xy).mpr v.1))
  apply aw_contact sym cover de r
  intro t et frozen
  apply aw_contact sym cover de (mt_join sym s r)
  intro u eu fixed
  apply aw_contact sym cover de (mt_join sym (mt_join sym s r) r)
  intro v ev stop
  have yu := (fixed e y ⟨x,ex,xy⟩).mp eu
  have zv := (stop e z ⟨y,⟨x,ex,xy⟩,yz⟩).mp ev
  have xe := (hold _ _ ex e (.inl rfl)).mp de.1
  have go {i j k : X} (same : SameRow Q i j) (ki : Q k i) : Q k j :=
    sym _ _ ((same _).mp (sym _ _ ki))
  have neT : ¬ SameRow Q t e := fun h => forbid et frozen (go (fun j => (h j).symm) xe)
  have neU : ¬ SameRow Q u e := fun h => sep de.1 (.inl ⟨xe,go h yu⟩)
  have neV : ¬ SameRow Q v e := fun h => sep de.1 (.inr (.inl ⟨xe,go h zv⟩))
  have lift {i j k : X} (ik : SameRow Q i k) (jk : SameRow Q j k) : SameRow Q i j :=
    fun w => (ik w).trans (jk w).symm
  have offU : ¬ SameRow Q u t := fun h =>
    forbid et frozen ((frozen _ _ xy).mpr (go h yu))
  have offV : ¬ SameRow Q v t := fun h =>
    forbid et frozen ((frozen _ _ xy).mpr ((frozen _ _ yz).mpr (go h zv)))
  have clash : ¬ SameRow Q v u := fun h => sep eu (.inr (.inr ⟨yu,go h zv⟩))
  have a := (all u eu).resolve_left neU
  have b := (all v ev).resolve_left neV
  rcases (all t et).resolve_left neT with h|h
  · exact clash (lift (b.resolve_left (fun i => offV (lift i h))) (a.resolve_left (fun i => offU (lift i h))))
  exact clash (lift (b.resolve_right (fun i => offV (lift i h))) (a.resolve_right (fun i => offU (lift i h))))

/-- An image of a contact at the exception supplies a cycle at
every transported reference, by conjugating the exchange twice. -/
theorem aw_rotation (sym : ∀ x y, Q x y → Q y x) (de : mt_st_dir Q e o)
    (m : Generation.Parallel Q M) (eo : M e o) (oe : M o e)
    (d : Bridge Q Q D) (et : D e t) (ot : Q o t)
    (h : Bridge Q Q H) (ea : H e a) (ob : H o b) :
    ∃ T, mt_st_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j := by
  obtain ⟨c,tc⟩ := h.left t
  obtain ⟨v,ov⟩ := d.left o
  obtain ⟨w,vw⟩ := h.left v
  have k := rr_compose d h
  have ec : Chain D H e c := ⟨t,et,tc⟩
  have ow : Chain D H o w := ⟨v,ov,vw⟩
  have bc := (h.edge ob tc).mp ot
  exact mt_st_product sym (mt_st_bridge de h ea ob) (ir_parallel h m)
    ⟨e,o,ea,ob,eo⟩ ⟨o,e,ob,ea,oe⟩ (ir_parallel k m)
    ⟨e,o,ec,ow,eo⟩ ⟨o,e,ow,ec,oe⟩ (sym _ _ bc)
    (fun wb => (mt_st_bridge de k ec ow).2.2.2.2.1 ⟨b,sym _ _ bc,wb⟩)

/-- When the exception is occupied, a contact cannot be aligned
there. No transport of the target of a step is needed. -/
theorem aw_exclude (sym : ∀ x y, Q x y → Q y x)
    (de : mt_st_dir Q e o) (m : Generation.Parallel Q M) (eo : M e o) (oe : M o e)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (axis : ∀ x, Radial Q e x → x=e ∨ x=o)
    (d : Bridge Q Q D) (fe : D f e) (back : sx_quiet Q f e)
    (pin : ∀ z, sx_quiet Q f z → Q z e → z=e)
    (h : Bridge Q Q H) (xo : H x o) (xe : Q x e) : False := by
  obtain ⟨t,et⟩ := h.left e
  have rot {U : X → X → Prop} {a b : X} (p : Bridge Q Q U) (ea : U e a) (ob : U o b) :=
    aw_rotation sym de m eo oe h et ((h.edge xo et).mp xe) p ea ob
  have cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, mt_st_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j := by
    intro i ei
    obtain ⟨u,_,v,iu,z,rz,row⟩ := loc i (sym _ _ ei)
    obtain ⟨_,p,fill⟩ := ex_bridge sym v
    have iz := fill _ _ _ iu (fun j => (row j).symm)
    rcases axis z rz with rfl|rfl
    · obtain ⟨b,bo⟩ := p.right o
      exact ⟨i,b,mt_st_bridge de p.flip iz bo,.inl rfl,rot p.flip iz bo⟩
    obtain ⟨a,ae⟩ := p.right e
    exact ⟨a,i,mt_st_bridge de p.flip ae iz,.inr rfl,rot p.flip ae iz⟩
  obtain ⟨j,jo⟩ := d.right o
  have fg := mt_st_bridge de d.flip fe jo
  have self : Bridge Q Q Eq :=
    ⟨fun w => ⟨w,rfl⟩,fun w => ⟨w,rfl⟩,by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  have iso (i) (a : Same Q e e i) (b : Same Q f e i) : i=e :=
    pin i (fun z rz iz => back z rz ((b z rz).mpr iz)) ((a e (.inl rfl)).mp de.1)
  apply aw_free sym cover (rot self rfl rfl) de de fg iso
  intro N s hold swing
  apply aw_free sym cover (rot d.flip fe jo) de fg de (fun i q p => iso i p q)
  intro T r keep move
  exact aw_count sym cover de fg iso r move keep s swing hold

/-- Reverse silence follows in the stationary case. If e met the
partner of f, conjugating the exchange by the transverse bridge
would carry e to a label silent at e but still meeting that partner.
The original displacement then produces a contact at e silent at f,
contrary to isolation of e. -/
theorem aw_back (sym : ∀ x y, Q x y → Q y x) (de : mt_st_dir Q e o)
    (m : Generation.Parallel Q M) (eo : M e o) (oe : M o e)
    (d : Bridge Q Q D) (fe : D f e) (ef : sx_quiet Q e f)
    (pin : ∀ z, sx_quiet Q f z → Q z e → z=e) : sx_quiet Q f e := by
  obtain ⟨g,go⟩ := d.right o
  have fg := mt_st_bridge de d.flip fe go
  have off := ef e (.inl rfl)
  have eg : ¬ Q e g := by
    intro eg
    have qo := mt_st_quiet sym fg
      (fun h => ef o (.inr de.2.2.2.2.1) (sym _ _ h))
      (fun h => de.2.2.2.2.1 ⟨g,eg,h⟩)
    let N := ir_push (Reverse D) M
    have n : Generation.Parallel Q N := ir_parallel d.flip m
    have gf : N g f := ⟨o,e,go,fe,oe⟩
    have fg' : N f g := ⟨e,o,fe,go,eo⟩
    obtain ⟨u,eu⟩ := n.total e
    have fu := (n.compare (fun h => h e de.1) gf eu).mp
      (rb_shift_meet sym (sym _ _ eg) de.1)
    have qu : sx_quiet Q e u := fun t rt ut => ef t rt ((fu _ rt).mpr ut)
    have ug : Q u g := by
      have diff : ¬ ¬ Q u g := fun h =>
        (mt_st_exchange sym fg (parallel_reverse n) gf fg' eu).1 h eg
      rcases fg.2.2.2.2.2.2 u with uf|hit|silent
      · exact (diff (mt_st_disjoint sym fg uf)).elim
      · exact hit
      exact (diff (silent g (.inr fg.2.2.2.2.1))).elim
    obtain ⟨v,uv⟩ := m.total u
    have ov : Same Q f o v :=
      (m.compare (fun h => h f fg.1) eo uv).mp (mt_st_both sym fg eg ug)
    have fv : sx_quiet Q f v := fun t rt vt => qo t rt ((ov t rt).mpr vt)
    have ev := (m.compare (fun h => h e de.1) oe uv).mp
      (mt_equal sym de (.inr (.inr ⟨mt_st_quiet sym de de.2.1 de.2.2.1,qu⟩)))
    have eq := pin v fv ((ev e (.inl rfl)).mp de.1)
    exact fv g (.inr fg.2.2.2.2.1) (eq.symm ▸ eg)
  exact mt_st_quiet sym fg (fun h => off (sym _ _ h)) eg

/-- The stationary case needs turns only for contacts with e. -/
theorem aw_oneway (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (test : co_trials Q e o D)
    (hit : ∃ G u, sc_pair Q G G ∧ G e u ∧ Q e u ∧
      (e≠o → ∀ z, sx_next Q (sx_quiet Q e) z → Q z u → z=e))
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (fixed : rb_still Q e) : Origin Q o := by
  have ne := ex_live_e sym step
  have neq := mt_ne step free
  have axis (x : X) (r : Radial Q e x) : x=e ∨ x=o := by
    rcases co_axis test _ r with eq|⟨⟨_,_,p,ex⟩,_⟩
    · exact .inr eq
    have same := fixed _ _ p _ ex
    exact .inl (r.resolve_right fun h => ne fun t et => h ⟨t,et,(same _).mp et⟩).symm
  have contact := (ex_contact_of sym step q).2
  have no : ¬ Q o e := fun oe => (contact o e step.2.1).mp oe o (.inr miss) (sym _ _ oe)
  obtain ⟨t,r,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have te := (axis _ r).resolve_right fun h => no (h ▸ sym _ _ et)
  have ee : Q e e := te ▸ et
  obtain ⟨y,ey⟩ := step.1.total e
  have ry : Radial Q e y := by
    right
    rintro ⟨k,ek,yk⟩
    have same := (step.1.compare (fun h => h e (sym _ _ ek)) step.2.1 ey).mpr (rb_shift_meet sym ek yk)
    exact miss ⟨k,ek,(same k (.inl rfl)).mpr ek⟩
  have yo := (axis _ ry).resolve_left fun eq => free (eq ▸ ey)
  subst y
  have oo := (contact e o ey).mp ee o (.inr miss)
  intro t ot
  have de : mt_st_dir Q e o := by
    refine ⟨ee,no,oo,⟨t,ot⟩,miss,?_,?_⟩
    · intro x rx
      rcases axis x rx with eq|eq
      · subst x
        exact .inl (fun _ => Iff.rfl)
      subst x
      exact .inr (fun _ => Iff.rfl)
    intro x
    obtain ⟨u,ux⟩ := step.1.onto x
    rcases step.2.2 _ _ ux with ue|⟨w,rw,xw⟩
    · exact .inr (.inr ((contact _ _ ux).mp ue))
    exact (axis w rw).elim (fun s => .inl (s ▸ xw)) (fun s => .inr (.inl (s ▸ xw)))
  obtain ⟨G,u,p,eu,_,pin⟩ := hit
  have nf : ¬ Origin Q f := fun s => ne ((d.origin fe).mp s)
  have row := fixed _ _ p _ eu
  have one : ∀ z, sx_quiet Q f z → Q z e → z=e := fun z fz ze =>
    pin neq z ⟨f,nf,q,fz⟩ (sym _ _ ((row z).mp (sym _ _ ze)))
  have back := aw_back sym de step.1 ey step.2.1 d fe q one
  apply lc_stationary sym step free _ ⟨f,D,q,d,fe,test⟩ miss fixed t ot
  intro x xe
  obtain ⟨a,H,v,xa,ea⟩ := loc x xe
  exact ⟨a,H,v,xa,ea,fun eq => aw_exclude sym de step.1 ey step.2.1 loc axis d fe back one v (eq ▸ xa) xe⟩

/-- No image of a contact is required to avoid the marked exception.
After proving that the exception has an empty row this avoidance
follows at every contact. -/
theorem aw_direct (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (pos : ∃ G u, sc_pair Q G G ∧ G e u ∧ Q e u ∧
      (e≠o → ∀ z, sx_next Q (sx_quiet Q e) z → Q z u → z=e))
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D ∧
      ∀ a, Radial Q e a → a=o ∨ ∃ k, Q a k ∧ ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=a) :
    e≠o ∧ Origin Q o ∧ co_turns Q e o := by
  obtain ⟨f,D,q,d,fe,t,pins⟩ := trial
  have hit : ∃ G u, sc_pair Q G G ∧ G e u ∧ Q e u := by
    obtain ⟨G,u,p,eu,meet,_⟩ := pos
    exact ⟨G,u,p,eu,meet⟩
  have no := lc_no_cover sym step loc hit q (co_axis t) pins
  have axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a :=
    fun _ r => (co_axis t _ r).imp id And.left
  obtain ⟨ne,miss,_,fixed⟩ := cf_exception no axis
  have test : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D :=
    ⟨f,D,q,d,fe,t⟩
  have free := cf_free sym step ne test
  have zero : Origin Q o := by
    intro z oz
    have move : ¬ rb_still Q e := fun v =>
      aw_oneway sym step free loc q d fe t pos miss v z oz
    exact cf_moving sym step test axis fixed move z oz
  exact lc_turns sym step loc zero ⟨f,D,q,d,fe,t,pins⟩

end

/-! ## ReturnContactStill -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {H T U : X → X → Prop}

/-- The stationary exclusion argument only needs e to be separated in the two readings. -/
theorem cpx_exclude (sym : ∀ x y, Q x y → Q y x)
    (de : mt_st_dir Q e o) (m : Generation.Parallel Q M) (eo : M e o) (oe : M o e)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (axis : ∀ x, Radial Q e x → x=e ∨ x=o)
    (d : Bridge Q Q D) (fe : D f e)
    (iso : ∀ i, Same Q e e i → Same Q f e i → i=e)
    (h : Bridge Q Q H) (xo : H x o) (xe : Q x e) : False := by
  obtain ⟨t,et⟩ := h.left e
  have rot {U : X → X → Prop} {a b : X} (p : Bridge Q Q U) (ea : U e a) (ob : U o b) :=
    aw_rotation sym de m eo oe h et ((h.edge xo et).mp xe) p ea ob
  have cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, mt_st_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j := by
    intro i ei
    obtain ⟨u,_,v,iu,z,rz,row⟩ := loc i (sym _ _ ei)
    obtain ⟨_,p,fill⟩ := ex_bridge sym v
    have iz := fill _ _ _ iu (fun j => (row j).symm)
    rcases axis z rz with rfl|rfl
    · obtain ⟨b,bo⟩ := p.right o
      exact ⟨i,b,mt_st_bridge de p.flip iz bo,.inl rfl,rot p.flip iz bo⟩
    obtain ⟨a,ae⟩ := p.right e
    exact ⟨a,i,mt_st_bridge de p.flip ae iz,.inr rfl,rot p.flip ae iz⟩
  obtain ⟨j,jo⟩ := d.right o
  have fg := mt_st_bridge de d.flip fe jo
  have self : Bridge Q Q Eq :=
    ⟨fun w => ⟨w,rfl⟩,fun w => ⟨w,rfl⟩,by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  apply aw_free sym cover (rot self rfl rfl) de de fg iso
  intro N s hold swing
  apply aw_free sym cover (rot d.flip fe jo) de fg de (fun i q p => iso i p q)
  intro T r keep move
  exact aw_count sym cover de fg iso r move keep s swing hold

/-- If every pair fixes the reference there are only two points
on its axis. Projecting just the contacts of e excludes an occupied exception. -/
theorem cpx_immobile (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (ax : pj_axis Q e o)
    (proj : ∀ x y, Q x e → Q y e → Same Q f x y → SameRow Q x y)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (fixed : rb_still Q e) : Origin Q o := by
  have ne := ex_live_e sym step
  have neq := mt_ne step free
  have axis (x : X) (r : Radial Q e x) : x=e ∨ x=o := by
    rcases ax _ r with eq|⟨⟨_,_,p,ex⟩,_⟩
    · exact .inr eq
    have same := fixed _ _ p _ ex
    exact .inl (r.resolve_right fun h => ne fun t et => h ⟨t,et,(same _).mp et⟩).symm
  have contact := (ex_contact_of sym step q).2
  have no : ¬ Q o e := fun oe => (contact o e step.2.1).mp oe o (.inr miss) (sym _ _ oe)
  obtain ⟨t,r,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have te := (axis _ r).resolve_right fun h => no (h ▸ sym _ _ et)
  have ee : Q e e := te ▸ et
  obtain ⟨y,ey⟩ := step.1.total e
  have ry : Radial Q e y := by
    right
    rintro ⟨k,ek,yk⟩
    have same := (step.1.compare (fun h => h e (sym _ _ ek)) step.2.1 ey).mpr (rb_shift_meet sym ek yk)
    exact miss ⟨k,ek,(same k (.inl rfl)).mpr ek⟩
  have yo := (axis _ ry).resolve_left fun eq => free (eq ▸ ey)
  subst y
  have oo := (contact e o ey).mp ee o (.inr miss)
  have iso (i) (a : Same Q e e i) (b : Same Q f e i) : i=e :=
    ((ax _ (.inl rfl)).resolve_left neq).2 _ (proj e i ee ((a _ (.inl rfl)).mp ee) b)
  intro label edge
  have dir : mt_st_dir Q e o := by
    refine ⟨ee,no,oo,⟨label,edge⟩,miss,?_,?_⟩
    · intro x rx
      rcases axis x rx with eq|eq
      · subst x
        exact .inl (fun _ => Iff.rfl)
      subst x
      exact .inr (fun _ => Iff.rfl)
    intro x
    obtain ⟨v,vx⟩ := step.1.onto x
    rcases step.2.2 _ _ vx with ve|⟨w,rw,xw⟩
    · exact .inr (.inr ((contact _ _ vx).mp ve))
    exact (axis w rw).elim (fun s => .inl (s ▸ xw)) (fun s => .inr (.inl (s ▸ xw)))
  have one (x : X) (xe : Q x e) : ∃ D, Bridge Q Q D ∧ D x e := by
    obtain ⟨a,H,h,xa,ea⟩ := loc x xe
    have away : a≠o := fun eq =>
      cpx_exclude sym dir step.1 ey step.2.1 loc axis d fe iso h (eq ▸ xa) xe
    exact ⟨H,h,((axis a (co_radial ax neq ea)).resolve_right away) ▸ xa⟩
  have two (x z : X) (ez : Q e z) (xz : Q x z) : ∃ D, Bridge Q Q D ∧ D x e := by
    obtain ⟨D,d,ze⟩ := one _ (sym _ _ ez)
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨T,m,ue⟩ := one u ((d.edge xu ze).mp xz)
    exact ⟨_,rr_compose d m,u,xu,ue⟩
  have only (x : X) (off : ¬ Q x x) : x=o := by
    refine (axis x (.inr ?_)).resolve_left (fun eq => off (eq.symm ▸ ee))
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    exact off ((d.edge xe xe).mpr ee)
  let x := label
  have ox : Q o x := edge
  have rx : Radial Q e x := by
    right
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    obtain ⟨b,ob⟩ := d.left o
    have bo := only b (fun loop => oo ((d.edge ob ob).mpr loop))
    exact no (bo ▸ (d.edge ob xe).mp ox)
  exact (axis x rx).elim (fun eq => no (eq ▸ ox)) (fun eq => oo (eq ▸ ox))

end

/-! ## ReturnOrbitMatch -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c h k x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {H J : X → X → Prop}

/-- One comparison with u is used throughout. Move its second argument
to v. Among labels sharing a transverse direction with e, ask which z
matches v through a preimage of the first motion. -/
def oc_matches (Q : X → X → Prop) (e o u : X) (D : X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J v, sc_pair Q H J ∧ co_overlap Q D H ∧ J u v ∧
    ∀ z, (sx_next Q (sx_quiet Q e) z ∧ ∃ y, H y z ∧ Q y v) ↔ z=a

/-- Transporting v once more turns the preimage comparison into a
single column test, for any choice of names. -/
theorem oc_preimage (p : sc_pair Q H J) (vk : J v k) (z : X) :
    (∃ y, H y z ∧ Q y v) ↔ Q z k := by
  constructor
  · rintro ⟨y,yz,yv⟩
    exact (p.2.2 yz vk).mp yv
  obtain ⟨y,yz⟩ := p.1.2.1 z
  exact fun zk => ⟨y,yz,(p.2.2 yz vk).mpr zk⟩

/-- An isolated match forces the actual second image. This uses
neither an origin nor any coordinate construction. -/
theorem oc_target (eu : Q e u) (ra : Radial Q e a) (p : sc_pair Q H J)
    (uv : J u v)
    (matchAt : ∀ z, (sx_next Q (sx_quiet Q e) z ∧ ∃ y, H y z ∧ Q y v) ↔ z=a) :
    (∀ x y, H e x → H x y → y=a) ∧
    ∃ k, J v k ∧ sx_next Q (sx_quiet Q e) a ∧ Q a k ∧
      ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=a := by
  obtain ⟨k,vk⟩ := p.2.1.1 v
  obtain ⟨sa,am⟩ := (matchAt a).mpr rfl
  have ak := (oc_preimage p vk _).mp am
  have pin := fun z s r => (matchAt z).mp ⟨s,(oc_preimage p vk _).mpr r⟩
  refine ⟨?_,k,vk,sa,ak,pin⟩
  intro x y ex xy
  have ey : Chain H H e y := ⟨x,ex,xy⟩
  have yk := (p.2.2 xy vk).mp ((p.2.2 ex uv).mp eu)
  have ay := ((sc_double p).1.2.2 ey a).mp
    (total_aligned_flip (show Aligned Q e a from ⟨_,ra,fun _ => Iff.rfl⟩))
  have row := ge_touch ay ak yk
  obtain ⟨b,nb,eb,ba⟩ := sa
  exact pin y ⟨b,nb,eb,fun t rt yt => ba t rt ((row t).mpr yt)⟩ yk

/-- All old trials can be recovered with the same angular layer at
every target and just two images of the chosen motion. -/
theorem oc_trials (eu : Q e u) (r : oc_matches Q e o u D) :
    co_trials Q e o D ∧
    ∀ a, Radial Q e a → a=o ∨ ∃ k, Q a k ∧
      ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=a := by
  constructor
  · intro a ra
    rcases r a ra with eq|⟨H,J,v,p,c,uv,h⟩
    · exact .inl eq
    obtain ⟨fix,k,_,sa,ak,pin⟩ := oc_target eu ra p uv h
    obtain ⟨x,ex⟩ := p.1.1 e
    obtain ⟨y,xy⟩ := p.1.1 x
    have xa : H x a := fix x y ex xy ▸ xy
    exact .inr ⟨H,J,sx_next Q (sx_quiet Q e),k,p,
      fun _ first next => next _ _ _ (first x ex) xa,sa,ak,pin,c⟩
  intro a ra
  rcases r a ra with eq|⟨H,J,v,p,_,uv,h⟩
  · exact .inl eq
  obtain ⟨_,k,_,_,ak,pin⟩ := oc_target eu ra p uv h
  exact .inr ⟨k,ak,pin⟩

end

/-! ## ReturnOrbitCollapse -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a d h k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {A B H J : X → X → Prop} {S : X → Prop}

/-- The origin and a transverse trial at the reference control
the two possible directions before calibration. -/
theorem oc_axes (g : co_stage Q e o) (trial : co_trials Q e o D) :
    (∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z) ∧
    (∀ {y x}, ¬ Origin Q y → Aligned Q e y → sx_quiet Q y x → sx_quiet Q e x) ∧
    ∀ {x}, ¬ Origin Q x → sx_quiet Q e x → ¬ Aligned Q e x := by
  obtain ⟨M,step⟩ := g.2.2.1
  have live := ex_live_e g.1 step
  have zero := g.2.1
  have ne : e≠o := fun eq => live (eq.symm ▸ zero)
  obtain ⟨_,_,r,se,ek,pin⟩ := co_ref trial ne
  have h := sx_graph g.1 zero live
  have self : ¬ sx_quiet Q e e := fun q =>
    zero e (((ex_contact_of g.1 step q).2 _ _ step.2.1).mpr q)
  refine ⟨co_one_time g r se ek pin,?_,?_⟩
  · intro y x ny ey yx
    exact (sc_transfer h).mpr ((ev_axis_quiet (co_axes g)
      ((h.origin _).mp zero) ((aligned_change h _ _).mp ey)
      (fun z => ny ((h.origin _).mpr z)) x).mp ((sc_transfer h).mp yx))
  intro x nx q a
  exact tr_away ((h.origin _).mp zero) (co_axes g)
    (fun k => self ((sc_transfer h).mpr k))
    (fun z => nx ((h.origin _).mpr z)) ((sc_transfer h).mp q) ((aligned_change h _ _).mp a)

/-- A trajectory ending at a live radial point factors through two
identical actions before choosing either face. -/
theorem oc_factor (g : co_stage Q e o) (trial : co_trials Q e o D)
    {W : (X → X → Prop) → X → X → Prop}
    (run : sc_run Q e S W) (sa : S a) (na : ¬ Origin Q a) (ea : Aligned Q e a)
    (m : sc_pair Q M N) : sc_factor Q M (W M) := by
  obtain ⟨angle,next,away⟩ := oc_axes g trial
  have h := run (fun A B =>
    ((∀ x, A x → sx_quiet Q e x) ∧ sc_factor Q M (Chain (B M) M)) ∨
    ((∀ x, A x → Aligned Q e x) ∧ sc_factor Q M (B M)))
    (.inl ⟨fun _ a => a,M,N,m,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩)
    (by
      rintro A B (⟨one,sq⟩|⟨two,sq⟩)
      · refine .inr ⟨?_,sq⟩
        rintro x ⟨y,ny,ay,yx⟩
        exact angle x ⟨y,ny,one _ ay,yx⟩
      refine .inl ⟨?_,sc_extend m sq⟩
      rintro x ⟨y,ny,ay,yx⟩
      exact next ny (two _ ay) yx)
  exact (h.resolve_left fun k => away na (k.1 a sa) ea).2

/-- The column can always be obtained from the same initial hit.
No target-specific choice of isolating comparison is necessary. -/
theorem oc_of_trials (g : co_stage Q e o) (d : Bridge Q Q D)
    (trial : co_trials Q e o D) (ef : sx_quiet Q e f) (fe : D f e)
    (eu : Q e u) : oc_matches Q e o u D := by
  intro a ra
  rcases trial a ra with eq|⟨M,N,S,k,m,w,sa,ak,_,_⟩
  · exact .inl eq
  have na : ¬ Origin Q a := fun z => z k ak
  obtain ⟨_,r,ea⟩ := co_trace m w
  obtain ⟨H,J,p,_,sq⟩ := oc_factor g trial r sa na ⟨a,ra,fun _ => Iff.rfl⟩ m
  obtain ⟨x,ex,xa⟩ := (sq _ _).mp ea
  obtain ⟨v,uv⟩ := p.2.1.1 u
  have nf : ¬ Origin Q f := fun z => (d.origin fe).mp z u eu
  have fa := co_along g (fun z => z u eu) na ra (co_reverse g nf ef)
  have matchA := (p.2.2 ex uv).mp eu
  refine .inr ⟨H,J,v,p,co_of_natural d p (mt_every g d trial p) eu,uv,?_⟩
  intro z
  constructor
  · rintro ⟨sz,ma⟩
    obtain ⟨l,vl⟩ := p.2.1.1 v
    have zl := (oc_preimage p vl z).mp ma
    have row := ge_touch (co_on_line g a z ⟨a,ra,fun _ => Iff.rfl⟩
      ((oc_axes g trial).1 z sz)) ((p.2.2 xa vl).mp matchA) zl
    exact co_distinct g ra (fun t => (row t).symm)
  rintro rfl
  exact ⟨⟨f,nf,ef,fa⟩,x,xa,matchA⟩

end

/-! ## ReturnOrbitPin -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o b k x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {H J : X → X → Prop}

/-- Every comparison used to generate the matches already isolates the
reference among labels with a common transverse direction. -/
theorem oc_pin (sym : ∀ x y, Q x y → Q y x) (ne : e≠o)
    (eu : Q e u) (r : oc_matches Q e o u D) :
    sx_next Q (sx_quiet Q e) e ∧
    ∀ z, sx_next Q (sx_quiet Q e) z → Q z u → z=e := by
  obtain ⟨H,J,v,p,_,uv,mt⟩ := (r e (.inl rfl)).resolve_left ne
  obtain ⟨act,k,vk,se,ek,pin⟩ := oc_target eu (.inl rfl) p uv mt
  refine ⟨se,?_⟩
  intro z sz zu
  obtain ⟨x,ex⟩ := p.1.1 e
  obtain ⟨y,xy⟩ := p.1.1 x
  have ee : Chain H H e e := ⟨x,ex,act x y ex xy ▸ xy⟩
  have pp := sc_double p
  obtain ⟨b,zb⟩ := pp.1.1 z
  have bk := (pp.2.2 zb ⟨v,uv,vk⟩).mp zu
  obtain ⟨f,nf,ef,fz⟩ := id sz
  have eq := pin b ⟨f,nf,ef,oc_quiet sym pp zb fz⟩ bk
  have ze : Chain H H z e := eq ▸ zb
  obtain ⟨t,kt⟩ := pp.2.1.1 k
  exact pin z sz ((pp.2.2 ze kt).mpr ((pp.2.2 ee kt).mp ek))

end

/-! ## ReturnParallelLabEmpty -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h i j k l m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- Under a moving pair, the exceptional label would have to be an
isolated loop if it had any positive comparison. Forward transport
cannot map any other row into that loop. -/
theorem pmx_empty (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f)
    (joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y)
    (ax : pj_axis Q e o) (move : ¬ rb_still Q e) : Origin Q o := by
  have axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a :=
    fun _ r => (ax _ r).imp id And.left
  have no : ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a :=
    fun axes => pmx_fixed sym step loc q joint axes move
  obtain ⟨ne,miss,_,fixed⟩ := cf_exception no axis
  obtain ⟨b,be⟩ := (pmx_contact sym step q).1
  have alone (x : X) (ox : Q o x) : x=o := by
    have stop := rb_still_next sym fixed ox
    have rx : Radial Q e x := by
      right
      rintro ⟨k,ek,xk⟩
      exact move (rb_still_next sym (rb_still_next sym stop xk) (sym _ _ ek))
    rcases axis x rx with eq|⟨_,_,p,ex⟩
    · exact eq
    have row := stop _ _ (rb_shift_back p) e ex
    obtain rfl := rx.resolve_right fun h => h ⟨b,sym _ _ be,(row b).mpr (sym _ _ be)⟩
    exact (move stop).elim
  intro r h
  have oo : Q o o := alone r h ▸ h
  have fo : f≠o := fun eq => q o (.inr miss) (eq.symm ▸ oo)
  have oe : ¬ Q o e := fun hit => ne (alone e hit)
  obtain ⟨t,rt,et⟩ := (step.2.2 _ _ step.2.1).resolve_left oe
  obtain ⟨_,_,p,pt⟩ := (axis _ rt).resolve_left (fun eq => oe (eq ▸ sym _ _ et))
  have out : ¬ Aligned Q e f := by
    intro ef
    obtain ⟨_,_,m,ef'⟩ := (axis _ (co_radial ax ne ef)).resolve_left fo
    exact oc_quiet sym (rb_shift_back m) ef' q t rt et
  obtain ⟨v,tv⟩ := step.1.1 t
  have vo : v≠o := fun eq => ((pmx_contact sym step q).2 _ _ tv).mp (sym _ _ et)
    o (.inr miss) (eq.symm ▸ oo)
  obtain ⟨x,xo⟩ := step.1.2.1 o
  have xne : x≠o := by
    intro eq
    subst x
    exact oe (sym _ _ ((pmx_row sym step.1 xo step.2.1 (fun _ => Iff.rfl) o).mp oo))
  have spread {i j u k} (io : M i o) (ju : M j u) (ik : Q i k) (jk : Q j k) : u=o := by
    have ko : Radial Q k o := by
      right
      rintro ⟨s,ks,os⟩
      have kEq := alone k (sym _ _ ((alone s os) ▸ ks))
      have ii := alone i (sym _ _ (kEq ▸ ik))
      subst i
      exact oe (sym _ _ ((pmx_row sym step.1 io step.2.1 (fun _ => Iff.rfl) o).mp oo))
    have same := step.1.2.2 (fun z => z i (sym _ _ ik)) io ju (rb_shift_meet sym ik jk)
    exact alone u (sym _ _ ((same _ ko).mp oo))
  have tx : Aligned Q t x :=
    ⟨x,.inr (fun ⟨k,tk,xk⟩ => vo (spread xo tv xk tk)),fun _ => Iff.rfl⟩
  have ex := total_aligned_flip ((p.1.2.2 pt x).mpr (total_aligned_flip tx))
  obtain ⟨_,_,l,px⟩ := (axis _ (co_radial ax ne ex)).resolve_left xne
  obtain ⟨u,fu⟩ := step.1.1 f
  have uo : u≠o := fun eq => out (total_aligned_flip ((p.1.2.2 pt f).mpr
    ⟨t,.inr (fun ⟨k,fk,tk⟩ => vo (spread (eq ▸ fu) tv fk tk)),fun _ => Iff.rfl⟩))
  exact out (total_aligned_flip ((l.1.2.2 px f).mpr
    ⟨x,.inr (fun ⟨k,fk,xk⟩ => uo (spread xo fu xk fk)),fun _ => Iff.rfl⟩))

end

/-! ## ReturnParallelLabShift -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d m x y w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J U : X → X → Prop}

theorem pmx_detect (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (src : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ ∃ H J, sc_pair Q H J ∧ H e a)
    (axis : pj_axis Q e o) (zero : Origin Q o) (d : Bridge Q Q D) (xa : D x a)
    (m : sc_pair Q H J) (ea : H e a) (y : X) :
    (∃ b U, Bridge Q Q U ∧ U y b ∧ Aligned Q e b) ∨ sx_quiet Q x y := by
  obtain ⟨w,yw⟩ := d.left y
  rcases pmx_decide sym step (f:=o) (fun t _ => zero t) w with ⟨t,rt,wt⟩|silent
  · obtain ⟨⟨_,_,p,et⟩,_⟩ := (axis _ rt).resolve_left (fun eq => zero w (eq ▸ sym _ _ wt))
    obtain ⟨b,U,u,wb,eb⟩ := lc_touch sym src p et wt
    exact .inl ⟨_,_,rr_compose d u,⟨w,yw,wb⟩,eb⟩
  right
  apply rr_quiet d.flip xa yw
  intro t rt wt
  obtain ⟨v,rv,row⟩ := total_aligned_flip ((m.1.2.2 ea t).mpr
    (total_aligned_flip ⟨_,rt,fun _ => Iff.rfl⟩))
  exact silent _ rv (sym _ _ ((row w).mpr (sym _ _ wt)))

end

/-! ## ReturnParallelLabStage -/
section
open NativeIncidencePlane (Origin)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A H J : X → X → Prop}

theorem pmx_turns (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (zero : Origin Q o) (axis : pj_axis Q e o)
    (d : Bridge Q Q D) (fe : D f e)
    (seen : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x) :
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y := by
  have ne : e≠o := fun eq => pmx_live sym step (eq.symm ▸ zero)
  have src (x : X) (xe : Q x e) :
      ∃ a D, Bridge Q Q D ∧ D x a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨a,A,r,xa,ea⟩ := loc _ xe
    have away : a≠o := fun eq => (r.origin xa).mpr (eq.symm ▸ zero) e xe
    exact ⟨a,A,r,xa,((axis a (co_radial axis ne ea)).resolve_left away).1⟩
  have ident : Bridge Q Q Eq := ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
    by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  intro y
  rcases pmx_detect sym step src axis zero d fe (sc_refl Q) rfl y with yes|fy
  · exact yes
  rcases pmx_detect sym step src axis zero ident (show e=e from rfl) (sc_refl Q) rfl y with yes|ey
  · exact yes
  exact ⟨y,Eq,ident,rfl,y,zero_axis (seen y ey fy),fun _ => Iff.rfl⟩

/-- A chart-free setting for forward displacement. -/
def pmx_stage (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ ¬ Origin Q e ∧ pj_axis Q e o ∧
  (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧
  (¬ ∀ y, Aligned Q e y) ∧
  ∃ f, ¬ Origin Q f ∧ ∀ x, sx_quiet Q f x ↔ Aligned Q e x

theorem pmx_stage_of (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (ax : pj_axis Q e o) (move : ¬ rb_still Q e)
    (proj : ∀ x y u v, M x u → M y v → Q x e → Q y e → sx_quiet Q f u → sx_quiet Q f v → SameRow Q x y)
    (joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y) :
    pmx_stage Q e o := by
  have z := pmx_empty sym step loc q joint ax move
  have ne := pmx_live sym step
  have nf : ¬ Origin Q f := fun h => ne ((d.origin fe).mp h)
  have away : e ≠ o := fun eq => ne (eq.symm ▸ z)
  have back := lc_transverse sym ax z q d fe
  have seen (x : X) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x :=
    fun t xt => z t ((joint x o ex fx (fun k _ => z k) (fun k _ => z k) t).mp xt)
  refine ⟨sym,z,ne,ax,pmx_turns sym step loc z ax d fe seen,ge_off sym nf q,f,nf,?_⟩
  intro x
  constructor
  · intro fx
    rcases pmx_decide sym step q x with ⟨t,rt,xt⟩|ex
    · obtain ⟨⟨_,_,p,et⟩,_⟩ := (ax t rt).resolve_left
        (fun eq => z x (eq ▸ sym _ _ xt))
      obtain ⟨a,ra,ea⟩ := (step.2.2 _ _ step.2.1).resolve_left (z e)
      obtain ⟨⟨_,_,h,ha⟩,_⟩ := (ax a ra).resolve_left
        (fun eq => z e (eq ▸ sym _ _ ea))
      obtain ⟨b,bx⟩ := p.2.1.2.1 x
      have be := sym _ _ ((p.2.2 et bx).mpr (sym _ _ xt))
      have fb := oc_quiet sym (rb_shift_back (sc_swap sym p)) bx fx
      have fa := oc_quiet sym h ha back
      have silent {i j} (ij : M i j) (fi : sx_quiet Q f i) : sx_quiet Q f j := by
        have sm := step.1.2.2 nf ij step.2.1
          (fun w rw => ⟨fun u => (fi w rw u).elim,fun u => (z w u).elim⟩)
        exact fun w rw h => back w rw ((sm w rw).mp h)
      obtain ⟨u,au⟩ := step.1.1 a
      obtain ⟨v,bv⟩ := step.1.1 b
      have ab := proj a b u v au bv (sym _ _ ea) be (silent au fa) (silent bv fb)
      exact (p.2.1.2.2 bx e).mp ⟨a,ra,ab⟩
    exact ⟨x,zero_axis (seen x ex fx),fun _ => Iff.rfl⟩
  intro ex
  rcases ax x (co_radial ax away ex) with eq|⟨⟨_,_,m,ex'⟩,_⟩
  · subst x
    exact fun t _ => z t
  exact oc_quiet sym m ex' back

theorem pmx_zero (g : pmx_stage Q e o) (z : Origin Q x) : x=o :=
  co_only g.2.2.2.1 (fun eq => g.2.2.1 (eq.symm ▸ g.2.1)) g.2.2.2.2.2.1
    (fun _ => ⟨x,zero_axis z,fun _ => Iff.rfl⟩)

theorem pmx_axis (g : pmx_stage Q e o) (a : Aligned Q e x) :
    x=o ∨ ∃ H J, sc_pair Q H J ∧ H e x :=
  (g.2.2.2.1 _ (co_radial g.2.2.2.1
    (fun eq => g.2.2.1 (eq.symm ▸ g.2.1)) a)).imp id And.left

/-- A forward motion fixing the empty row cannot change the
direction of any input. -/
theorem pmx_aligned (g : pmx_stage Q e o) (m : pmx_map Q M)
    (oo : M o o) (xy : M x y) : Aligned Q x y := by
  obtain ⟨f,nf,line⟩ := g.2.2.2.2.2.2
  obtain ⟨a,D,d,xa,ea⟩ := g.2.2.2.2.1 x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨k,kf⟩ := d.right f
  have nk : ¬ Origin Q k := fun z => nf ((d.origin kf).mp z)
  have kx := rr_quiet d.flip kf xa ((line _).mpr ea)
  have z := g.2.1
  have ky : sx_quiet Q k y := by
    have se := m.2.2 nk xy oo (fun t rt =>
      ⟨fun u => (kx t rt u).elim,fun u => (z t u).elim⟩)
    exact fun t rt yt => z t ((se t rt).mp yt)
  have eb := (line _).mp (rr_quiet d kf yb ky)
  apply (ir_aligned d xa yb).mpr
  rcases pmx_axis g ea with eq|⟨_,_,p,pa⟩
  · subst a
    exact total_aligned_flip ⟨o,zero_axis z,fun _ => Iff.rfl⟩
  exact total_aligned_flip ((p.1.2.2 pa b).mp (total_aligned_flip eb))

end

/-! ## ReturnParallelLabReflect -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b d h k l m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P T : X → X → Prop}

theorem pmx_pair (g : pmx_stage Q e o) (p : sc_pair Q H J) :
    pmx_map Q H ∧ H o o := by
  have s := sx_graph g.1 g.2.1 g.2.2.1
  obtain ⟨a,oa⟩ := p.1.1 o
  exact ⟨pmx_of (parallel_under s.reverse (sc_link g.1 s p).parallel),
    pmx_zero g ((sc_origin p oa).mp g.2.1) ▸ oa⟩

/-- Reach any desired label by a forward displacement. -/
theorem pmx_move (g : pmx_stage Q e o) (m : pmx_map Q M) (oe : M o e)
    (x : X) : ∃ H, pmx_map Q H ∧ H o x := by
  obtain ⟨a,D,d,xa,ea⟩ := g.2.2.2.2.1 x
  rcases pmx_axis g ea with eq|⟨H,J,p,pa⟩
  · subst a
    exact ⟨Eq,(pmx_pair g (sc_refl Q)).1,(pmx_zero g ((d.origin xa).mpr g.2.1)).symm⟩
  obtain ⟨u,ou⟩ := d.left o
  have oo : D o o := pmx_zero g ((d.origin ou).mp g.2.1) ▸ ou
  exact ⟨_,pmx_push d.flip (pmx_join m (pmx_pair g p).1),o,a,oo,xa,e,oe,pa⟩

/-- A changed row cannot share a positive comparison with any
fixed row. No reflection is used here. -/
theorem pmx_spread (g : pmx_stage Q e o) (m : pmx_map Q M) (oo : M o o)
    (xy : M x y) :
    SameRow Q x y ∨ ∀ a b, M a b → SameRow Q a b → Radial Q a x := by
  obtain ⟨z,r,row⟩ := pmx_aligned g m oo xy
  rcases r with eq|miss
  · subst z
    exact .inl row
  right
  intro a b ab fixed
  right
  rintro ⟨t,ha,xt⟩
  have nt : ¬ Origin Q t := fun h => h x (g.1 _ _ xt)
  have sm := m.2.2 nt ab xy (rb_shift_meet g.1 ha xt)
  exact miss ⟨t,xt,(row t).mpr ((sm t (.inl rfl)).mp ((fixed t).mp ha))⟩

/-- Fixing two marks suffices for a forward displacement to fix
every row. -/
theorem pmx_rigid (g : pmx_stage Q e o) (m : pmx_map Q M) (oo : M o o)
    (ee : M e e) (xy : M x y) : SameRow Q x y := by
  rcases pmx_spread g m oo xy with row|off
  · exact row
  have ex : Aligned Q e x := ⟨x,off _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  rcases pmx_axis g ex with eq|⟨_,_,p,px⟩
  · subst x
    exact pmx_row g.1 m oo xy (fun _ => Iff.rfl)
  apply False.elim
  apply g.2.2.2.2.2.1
  intro a
  obtain ⟨b,ab⟩ := m.1 a
  rcases pmx_spread g m oo ab with fixed|sep
  · exact total_aligned_flip ((p.1.2.2 px a).mpr
      ⟨x,off _ _ ab fixed,fun _ => Iff.rfl⟩)
  exact ⟨a,sep _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩

/-- Precompose an arbitrary forward map so that the composite fixes
the empty row and the reference. -/
theorem pmx_normal (g : pmx_stage Q e o) (m : pmx_map Q M) (oe : M o e)
    (p : pmx_map Q P) : ∃ H, pmx_map Q H ∧
      ∀ x y, Chain H P x y → SameRow Q x y := by
  obtain ⟨a,ao⟩ := p.2.1 o
  obtain ⟨T,t,oa⟩ := pmx_move g m oe a
  have n := pmx_join t p
  have oo : Chain T P o o := ⟨a,oa,ao⟩
  obtain ⟨b,be⟩ := n.2.1 e
  have eb := total_aligned_flip (pmx_aligned g n oo be)
  rcases pmx_axis g eb with eq|⟨H,J,h,hb⟩
  · subst b
    have row := pmx_row g.1 n oo be (fun _ => Iff.rfl)
    exact False.elim (g.2.2.1 fun v ev => g.2.1 v ((row v).mpr ev))
  obtain ⟨l,hold⟩ := pmx_pair g h
  refine ⟨_,pmx_join l t,?_⟩
  rintro x y ⟨z,⟨u,xu,uz⟩,zy⟩
  exact pmx_rigid g (pmx_join l n) ⟨o,hold,oo⟩ ⟨b,hb,be⟩ ⟨u,xu,z,uz,zy⟩

/-- Every forward displacement in this setting reflects every
live projection. It need not be the displacement of the datum. -/
theorem pmx_reflect (g : pmx_stage Q e o) (m : pmx_map Q M) (oe : M o e)
    (p : pmx_map Q P) : Generation.Parallel Q P := by
  obtain ⟨H,h,fix⟩ := pmx_normal g m oe p
  refine ⟨p.1,p.2.1,?_⟩
  intro k x y u v nk xu yv
  refine ⟨p.2.2 nk xu yv,?_⟩
  intro same
  obtain ⟨a,ax⟩ := h.2.1 x
  obtain ⟨b,by'⟩ := h.2.1 y
  have au := fix a u ⟨x,ax,xu⟩
  have bv := fix b v ⟨y,by',yv⟩
  exact h.2.2 nk ax by' (fun t rt => (au t).trans ((same t rt).trans (bv t).symm))

end

/-! ## ReturnReadingOrigin -/
section
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h j k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- When visibility holds in two directions the paired motions must miss a radial label. -/
theorem rg_partial (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f)
    (seen : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a := by
  intro axes
  have turn := lc_weak sym axes loc
  have live (x : X) : ¬ Origin Q x := by
    intro zero
    apply turn x
    rintro ⟨a,D,d,xa,ea⟩
    obtain ⟨_,_,p,v⟩ := ex_cover_axis axes ea
    exact ex_live_e sym step ((sc_origin p v).mpr ((d.origin xa).mp zero))
  have back := lc_reverse sym axes turn q
  obtain ⟨a,r,ea⟩ := (mt_decide sym step q e).resolve_right
    (fun silent => live e (seen e silent back))
  have off : ¬ Aligned Q e f := fun al =>
    lc_along sym axes turn (total_aligned_flip al) q a r ea
  have fa := lc_along sym axes turn (show Aligned Q e a from ⟨a,r,fun _ => Iff.rfl⟩) back
  exact lc_common sym step turn axes q off (sym _ _ ea) fa
    (fun y ey fy => live y (seen y ey fy))

/-- If every pair fixes the reference there are only two points
on its axis. The shift then forces the two quiet classes to intersect. -/
theorem rg_immobile (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (ax : pj_axis Q e o)
    (seen : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (fixed : rb_still Q e) : Origin Q o := by
  have ne := ex_live_e sym step
  have axis (x : X) (r : Radial Q e x) : x=e ∨ x=o := by
    rcases ax _ r with eq|⟨⟨_,_,p,ex⟩,_⟩
    · exact .inr eq
    have same := fixed _ _ p _ ex
    exact .inl (r.resolve_right fun h => ne fun t et => h ⟨t,et,(same _).mp et⟩).symm
  have contact := (ex_contact_of sym step q).2
  have no : ¬ Q o e := fun oe => (contact o e step.2.1).mp oe o (.inr miss) (sym _ _ oe)
  obtain ⟨t,r,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have te := (axis _ r).resolve_right fun h => no (h ▸ sym _ _ et)
  have ee : Q e e := te ▸ et
  obtain ⟨y,ey⟩ := step.1.total e
  have ry : Radial Q e y := by
    right
    rintro ⟨k,ek,yk⟩
    have same := (step.1.compare (fun h => h e (sym _ _ ek)) step.2.1 ey).mpr (rb_shift_meet sym ek yk)
    exact miss ⟨k,ek,(same k (.inl rfl)).mpr ek⟩
  have yo := (axis _ ry).resolve_left fun eq => free (eq ▸ ey)
  subst y
  have quiet := (contact e o ey).mp ee
  have nf : ¬ Origin Q f := fun z => ne ((d.origin fe).mp z)
  have ar : Radial Q e o := .inr miss
  have endpoints (t : X) (rt : Radial Q f t) : D t e ∨ D t o := by
    obtain ⟨j,tj,_,rj⟩ := d.ray fe rt
    exact (axis j rj).elim (fun h => .inl (h ▸ tj)) (fun h => .inr (h ▸ tj))
  have line (t : X) (rt : Radial Q f t) (w : X) (rw : Radial Q f w) :
      Aligned Q t w := by
    have al : Aligned Q e o := ⟨o,ar,fun _ => Iff.rfl⟩
    rcases endpoints t rt with p|p <;> rcases endpoints w rw with h|h
    · exact (ir_aligned d p h).mpr ⟨e,.inl rfl,fun _ => Iff.rfl⟩
    · exact (ir_aligned d p h).mpr al
    · exact (ir_aligned d p h).mpr (total_aligned_flip al)
    exact (ir_aligned d p h).mpr ⟨o,.inl rfl,fun _ => Iff.rfl⟩
  intro k ok
  have dis (z : X) (ez : sx_quiet Q e z) (fz : sx_quiet Q f z) : False := by
    have empty := seen z ez fz
    exact (axis _ (zero_axis empty)).elim
      (fun h => ne (h ▸ empty)) (fun h => empty k (h.symm ▸ ok))
  have off {a b} (ra : Radial Q f a) (rb : Radial Q e b) (ba : Q b a) : D a o := by
    apply (endpoints _ ra).resolve_left
    intro ae
    have row : SameRow Q f a := (ir_push_row d fe ae).mpr (fun _ => Iff.rfl)
    exact q b rb ((row b).mpr (sym _ _ ba))
  have back : sx_quiet Q f e := by
    intro a ra ea
    have ao := off ra (.inl rfl) ea
    apply dis o quiet
    intro b rb ob
    have row := (ir_push_row d ao (off rb ar ob)).mpr (fun _ => Iff.rfl)
    exact miss ⟨a,ea,sym _ _ ((row o).mpr (sym _ _ ob))⟩
  have ind (a : X) (ra : Radial Q f a) (re : Radial Q e a) : False := by
    rcases axis a re with h|h
    · exact back e (h ▸ ra) ee
    subst a
    apply dis o quiet
    intro b rb ob
    rcases endpoints o ra with oe|oo
    · have row := (ir_push_row d fe oe).mpr (fun _ => Iff.rfl)
      exact q o ar ((row o).mpr ((d.edge oe oe).mpr ee))
    exact quiet o ar ((d.edge oo (off rb ar ob)).mp ob)
  exact mt_intersect sym step q nf ind line ee back dis

/-- For a mobile reference the partner and its trial are unnecessary. -/
theorem rg_mobile (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (fixed : rb_still Q o) (move : ¬ rb_still Q e) : Origin Q o := by
  have nf : ¬ Origin Q f := fun h => ex_live_e sym step ((d.origin fe).mp h)
  obtain ⟨m,oe,alt⟩ := step
  obtain ⟨b,bf⟩ := m.onto f
  have be := (alt _ _ bf).resolve_right fun ⟨a,ra,fa⟩ => q _ ra fa
  have alone (x : X) (ox : Q o x) : x=o := by
    have stop := rb_still_next sym fixed ox
    have rx : Radial Q e x := by
      right
      rintro ⟨k,ek,xk⟩
      exact move (rb_still_next sym (rb_still_next sym stop xk) (sym _ _ ek))
    rcases axis x rx with eq|⟨_,_,p,ex⟩
    · exact eq
    have row := stop _ _ (rb_shift_back p) e ex
    obtain rfl := rx.resolve_right fun miss =>
      miss ⟨b,sym _ _ be,(row b).mpr (sym _ _ be)⟩
    exact (move stop).elim
  intro t ot
  have oo : Q o o := alone t ot ▸ ot
  apply nf
  intro u fu
  have uf := sym _ _ fu
  apply q u _ fu
  right
  rintro ⟨k,ek,uk⟩
  have ko : Radial Q k o := by
    right
    rintro ⟨z,kz,oz⟩
    obtain rfl := alone z oz
    exact move (rb_still_next sym (rb_still_next sym fixed (sym _ _ kz)) (sym _ _ ek))
  obtain ⟨x,xu⟩ := m.onto u
  have same := (m.compare (fun z => z e (sym _ _ ek)) oe xu).mpr (rb_shift_meet sym ek uk)
  obtain rfl := alone x (sym _ _ ((same o ko).mp oo))
  exact q e (.inl rfl) (sym _ _ ((dc_parallel_row sym m oe xu (fun _ => Iff.rfl) f).mpr uf))

/-- The omitted label has an empty row. No orbit comparison or
simultaneous product assumption is used. -/
theorem rg_empty (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (ax : pj_axis Q e o)
    (seen : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x) : Origin Q o := by
  have no := rg_partial sym step loc q seen
  have axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a :=
    fun _ r => (ax _ r).imp id And.left
  obtain ⟨ne,miss,_,fixed⟩ := cf_exception no axis
  have free : ¬ M e e := by
    intro ee
    have row := dc_parallel_row sym (parallel_reverse step.1) ee step.2.1 (fun _ => Iff.rfl)
    exact ne (((ax e (.inl rfl)).resolve_left ne).2 o row).symm
  intro z oz
  exact rg_mobile sym step q d fe axis fixed
    (fun v => rg_immobile sym step free q d fe ax seen miss v z oz) z oz

end

/-! ## ReturnContactVisible -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a d h x y z v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- Local separation at e and the radial tests suffice for the empty row. -/
theorem cpx_empty (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (ax : pj_axis Q e o)
    (proj : ∀ x y, Q x e → Q y e → Same Q f x y → SameRow Q x y) : Origin Q o := by
  have nf : ¬ Origin Q f := fun z => ex_live_e sym step ((d.origin fe).mp z)
  have no := cpx_partial sym step loc q d fe proj
  have axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a :=
    fun _ r => (ax _ r).imp id And.left
  obtain ⟨ne,miss,_,fixed⟩ := cf_exception no axis
  have free : ¬ M e e := by
    intro ee
    have row := dc_parallel_row sym (parallel_reverse step.1) ee step.2.1 (fun _ => Iff.rfl)
    exact ne (((ax e (.inl rfl)).resolve_left ne).2 o row).symm
  intro z oz
  exact rg_mobile sym step q d fe axis fixed
    (fun v => cpx_immobile sym step free loc q d fe ax proj miss v z oz) z oz

/-- Joint silence has been turned into actual emptiness. -/
theorem cpx_visible (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (ax : pj_axis Q e o) (proj : ∀ x y, Q x e → Q y e → Same Q f x y → SameRow Q x y)
    (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x := by
  have z := cpx_empty sym step loc q d fe ax proj
  have nf : ¬ Origin Q f := fun h => ex_live_e sym step ((d.origin fe).mp h)
  have row := cpx_quiet sym step q nf proj ex fx
    (show sx_quiet Q e o from fun t _ => z t) (fun t _ => z t)
  exact fun t xt => z t ((row t).mp xt)

end

/-! ## ReturnReadingPreserve -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J : X → X → Prop}

/-- At each nonexceptional radial target, a label keeping every old
positive reading after two passes must be this target. Existence of a
keeper and reflection of negative readings are both conclusions. -/
def rg_keep (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J, sc_pair Q H J ∧ co_overlap Q D H ∧
    ∀ z, (∀ t w, Q e t → Chain J J t w → Q z w) → z=a

theorem rg_target (p : sc_pair Q H J)
    (keep : ∀ z, (∀ t w, Q e t → Chain J J t w → Q z w) → z=a) :
    Chain H H e a ∧ (∀ z, SameRow Q a z → z=a) ∧
    ∀ t w, Chain J J t w → (Q e t ↔ Q a w) := by
  have m := sc_double p
  obtain ⟨z,ez⟩ := m.1.1 e
  have za := keep z (fun _ _ et tw => (m.2.2 ez tw).mp et)
  subst z
  exact ⟨ez,fun y row => keep y (fun _ w et tw => (row w).mp ((m.2.2 ez tw).mp et)),
    fun _ _ tw => m.2.2 ez tw⟩

theorem rg_keep_axis (r : rg_keep Q e o D) :
    pj_axis Q e o ∧
    ∀ a, Radial Q e a → a=o ∨ ∃ H J, sc_pair Q H J ∧ co_overlap Q D H ∧
      ∃ x, H e x ∧ H x a := by
  constructor
  · intro a ra
    rcases r _ ra with eq|⟨H,J,p,_,k⟩
    · exact .inl eq
    obtain ⟨ea,pin,_⟩ := rg_target p k
    exact .inr ⟨⟨_,_,sc_double p,ea⟩,pin⟩
  intro a ra
  rcases r _ ra with eq|⟨H,J,p,c,k⟩
  · exact .inl eq
  exact .inr ⟨H,J,p,c,(rg_target p k).1⟩

/-- Two positive comparisons already identify the reference row. -/
theorem rg_two (g : cf_seed Q e o M) :
    ∃ u v, Q e u ∧ Q e v ∧ ∀ z, Q z u → Q z v → SameRow Q e z := by
  have ne := ex_live_e g.1 g.2.1
  obtain ⟨f,nf,q⟩ := g.2.2.2.2
  obtain ⟨u,ru,eu⟩ := (g.2.1.2.2 _ _ g.2.1.2.1).resolve_left ((cf_empty g).1 e)
  obtain ⟨b,fb⟩ := ((cf_classify g f).2).resolve_left (fun eq => nf (eq.symm ▸ (cf_empty g).1))
  obtain ⟨v,h,k⟩ := cf_four_cross g nf q u b
  have ve := (h e (.inl rfl)).mp (g.1 _ _ eu)
  have ev := g.1 _ _ ve
  have vf := (k f (.inl rfl)).mpr (g.1 _ _ fb)
  have off : ¬ Aligned Q e v := by
    rintro ⟨r,er,row⟩
    exact q r er (g.1 _ _ ((row f).mpr vf))
  have nu : ¬ Origin Q u := fun z => z e (g.1 _ _ eu)
  refine ⟨u,v,eu,ev,?_⟩
  intro z zu zv
  exact cf_four_separate g ne (fun z => z e ve) off ((cf_four_change g ne nu ⟨u,ru,fun _ => Iff.rfl⟩ e z).mp
    (rb_shift_meet g.1 eu zu)) (rb_shift_meet g.1 ev zv)

/-- Every live row has a pair of positive comparisons that distinguish
it from every other row, allowing repeated names of the same row. -/
theorem rg_two_any (g : cf_seed Q e o M) (nx : ¬ Origin Q x) :
    ∃ u v, Q x u ∧ Q x v ∧ ∀ z, Q z u → Q z v → SameRow Q x z := by
  obtain ⟨a,D,d,xa,ea⟩ := g.2.2.2.1 x
  have ne : e≠o := fun h => ex_live_e g.1 g.2.1 (h.symm ▸ (cf_empty g).1)
  have no : a≠o := fun h => nx ((d.origin xa).mpr (h.symm ▸ (cf_empty g).1))
  obtain ⟨H,J,p,ha⟩ := (ct_partner g.2.2.1 (ct_aligned ne g.2.2.1 ea)).resolve_left no
  obtain ⟨u,v,eu,ev,sep⟩ := rg_two g
  obtain ⟨i,ui⟩ := p.2.1.1 u
  obtain ⟨j,vj⟩ := p.2.1.1 v
  obtain ⟨l,li⟩ := d.right i
  obtain ⟨r,rj⟩ := d.right j
  refine ⟨l,r,(d.edge xa li).mpr ((p.2.2 ha ui).mp eu),
    (d.edge xa rj).mpr ((p.2.2 ha vj).mp ev),?_⟩
  intro z zl zr
  obtain ⟨b,zb⟩ := d.left z
  obtain ⟨c,cb⟩ := p.1.2.1 b
  exact (ir_push_row d xa zb).mpr ((ge_rows p ha cb).mp (sep c
    ((p.2.2 cb ui).mpr ((d.edge zb li).mp zl)) ((p.2.2 cb vj).mpr ((d.edge zb rj).mp zr))))

theorem rg_exact_row (g : cf_seed Q e o M) (nx : ¬ Origin Q x)
    (add : ∀ t, Q x t → Q z t) : SameRow Q x z := by
  obtain ⟨u,v,xu,xv,sep⟩ := rg_two_any g nx
  exact sep z (add u xu) (add v xv)

end

/-! ## ReturnPositiveLabDatum -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h k l x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {B H J V : X → X → Prop}

/-- Keep only positive transport in the radial trial. -/
def pmv_keep (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ co_overlap Q D H ∧
    ∀ z, (∀ t w, Q e t → Chain J J t w → Q z w) → z=a

theorem pmv_axis (r : pmv_keep Q e o D) :
    ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  intro a ra
  rcases r _ ra with eq|⟨H,J,p,_,keep⟩
  · exact .inl eq
  have twice := pmv_join p p
  obtain ⟨z,ez⟩ := twice.1.1 e
  have za := keep z (fun _ _ et tw => twice.2.2 ez tw et)
  subst z
  exact .inr ⟨_,_,twice,ez⟩

theorem pmv_keep_of (r : rg_keep Q e o D) : pmv_keep Q e o D := by
  intro a ra
  rcases r _ ra with eq|⟨H,J,p,k⟩
  · exact .inl eq
  exact .inr ⟨H,J,pmv_of p,k⟩

/-- Two forward actions carry positive comparisons and return a
chosen mark. Only their composite is required to preserve directions.
The two relations need not be converses. -/
def pmv_turn (Q D : X → X → Prop) (x y : X) :=
  D x y ∧ (∀ a, ∃ b, D b a) ∧
  (∀ {a b c d}, D a c → D b d → Q a b → Q c d) ∧
  ∃ B, B y x ∧ (∀ a, ∃ b, B a b) ∧
    (∀ {a b c d}, B a c → B b d → Q a b → Q c d) ∧
    LineMotion Q (Chain D B)

theorem pmv_turn_of (d : Bridge Q Q D) (xy : D x y) : pmv_turn Q D x y := by
  refine ⟨xy,d.right,fun ac bd => (d.edge ac bd).mp,
    Reverse D,xy,d.right,fun ac bd => (d.edge ac bd).mpr,?_,?_,?_⟩
  · intro a
    obtain ⟨b,ab⟩ := d.left a
    exact ⟨a,b,ab,ab⟩
  · intro a
    obtain ⟨b,ab⟩ := d.left a
    exact ⟨a,b,ab,ab⟩
  rintro a b ⟨c,ac,bc⟩ k
  exact fc_aligned (d.flip.same_row ac bc)

/-- The one specified return at the marked point suffices to
establish that a live mark has a live preimage. -/
theorem pmv_live (h : pmv_turn Q D x y) (ny : ¬ Origin Q y) : ¬ Origin Q x := by
  obtain ⟨_,_,_,B,yx,tot,pos,_⟩ := h
  intro zero
  apply ny
  intro t yt
  obtain ⟨u,tu⟩ := tot t
  exact zero _ (pos yx tu yt)

/-- All comparisons are reflected by the turn once the forward
motions cover the axis. This uses the returned directions and does
not identify the two actions as inverse permutations. -/
theorem pmv_bridge (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y) (h : pmv_turn Q D x y) : Bridge Q Q D := by
  obtain ⟨_,onto,pos,B,_,tot,back,line⟩ := h
  have p : pmv_pair Q (Chain D B) (Chain D B) :=
    ⟨line,line,fun ⟨_,l,r⟩ ⟨_,s,t⟩ q => back r t (pos l s q)⟩
  have both := pmv_reflect sym axes outside p
  refine ⟨?_,onto,?_⟩
  · intro a
    obtain ⟨_,b,ab,_⟩ := line.1 a
    exact ⟨b,ab⟩
  intro a b c d ac bd
  obtain ⟨u,cu⟩ := tot c
  obtain ⟨v,dv⟩ := tot d
  have au : Chain D B a u := ⟨c,ac,cu⟩
  have bv : Chain D B b v := ⟨d,bd,dv⟩
  exact ⟨pos ac bd,fun cd => (both.2.2 au bv).mpr (back cu dv cd)⟩

/-- Without asking for a single reflected reading, recover the transverse
bridge and simultaneously upgrade all the paired radial trials. -/
theorem cpx_reflect (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (q : sx_quiet Q e f) (d : pmv_turn Q D f e) (r : pmv_keep Q e o D) :
    (∀ V a b, pmv_turn Q V a b → Bridge Q Q V) ∧ rg_keep Q e o D := by
  have out := ge_off sym (pmv_live d (ex_live_e sym step)) q
  refine ⟨fun _ _ _ => pmv_bridge sym (pmv_axis r) out,?_⟩
  intro a ra
  rcases r _ ra with eq|⟨H,J,p,k⟩
  · exact .inl eq
  exact .inr ⟨H,J,pmv_reflect sym (pmv_axis r) out p,k⟩

end

/-! ## ReturnProjectedTurn -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h k x y w v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {V : X → X → Prop}

/-- Only contacts of e are tested. One turn must carry the entire
set with the same transverse reading to the reference direction. -/
theorem cpx_project (r : pmv_keep Q e o D)
    (test : ∀ x, Q x e → ∃ V, Bridge Q Q V ∧
      ∀ y, Q y e → Same Q f x y → ∃ b, V y b ∧ Aligned Q e b) :
    (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
    ∀ x y, Q x e → Q y e → Same Q f x y → SameRow Q x y := by
  constructor
  · intro x xe
    obtain ⟨V,v,k⟩ := test x xe
    obtain ⟨a,xa,ea⟩ := k x xe (fun _ _ => Iff.rfl)
    exact ⟨a,V,v,xa,ea⟩
  intro x y xe ye matchF
  obtain ⟨V,v,k⟩ := test x xe
  obtain ⟨a,xa,ea⟩ := k x xe (fun _ _ => Iff.rfl)
  obtain ⟨b,yb,eb⟩ := k y ye matchF
  obtain ⟨w,ew⟩ := v.left e
  have aw := (v.edge xa ew).mp xe
  have bw := (v.edge yb ew).mp ye
  apply (ir_push_row v xa yb).mpr
  rcases pmv_cover (pmv_axis r) ea with oa|⟨_,_,p,h⟩
  · rcases pmv_cover (pmv_axis r) eb with ob|⟨_,_,p,h⟩
    · exact fun t => (oa t).symm.trans (ob t)
    exact ge_touch ((p.1.2.2 h a).mp (total_aligned_flip ea)) aw bw
  exact ge_touch (total_aligned_flip ((p.1.2.2 h b).mp (total_aligned_flip eb))) aw bw

/-- The local test holds in the recovered geometry with the same f. -/
theorem cpx_turn (g : cf_seed Q e o M) (s : co_stage Q e o)
    (trial : co_trials Q e o D) (nf : ¬ Origin Q f) (q : sx_quiet Q e f)
    (loc : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) :
    ∀ x, Q x e → ∃ V, Bridge Q Q V ∧
      ∀ y, Q y e → Same Q f x y → ∃ b, V y b ∧ Aligned Q e b := by
  have ne := ex_live_e g.1 g.2.1
  have away := (oc_axes s trial).2.2 nf q
  intro x xe
  obtain ⟨a,V,v,xa,ea⟩ := loc x xe
  refine ⟨V,v,?_⟩
  intro y ye same
  obtain ⟨b,yb⟩ := v.left y
  have row := cf_four_separate g ne nf away (rb_shift_meet g.1 xe ye) same
  have ab := (ir_push_row v xa yb).mp row
  obtain ⟨k,r,h⟩ := ea
  exact ⟨b,yb,k,r,fun t => (h t).trans (ab t)⟩

end

/-! ## ReturnStillWeakBase -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i k l x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {B H J P T V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- The axis lists the accessible labels and pins their rows.
There is no compatibility test on products of the raising pairs. -/
def still_weak (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_step Q e o M ∧
  ∃ f D, sx_quiet Q e f ∧ pmv_turn Q D f e ∧ pj_axis Q e o ∧
    ∀ x u, M x u → Q x e → ∃ a V, pmv_turn Q V x a ∧ Aligned Q e a ∧
      (sx_quiet Q f u → ∀ y v, M y v → Q y e → sx_quiet Q f v →
        ∃ b, pmv_turn Q V y b ∧ Aligned Q e b)

theorem still_weak_axis (r : pj_axis Q e o) :
    ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  intro a ra
  rcases r _ ra with eq|⟨⟨H,J,p,ea⟩,_⟩
  · exact .inl eq
  exact .inr ⟨H,J,pmv_of p,ea⟩

theorem still_weak_project (r : pj_axis Q e o) (xe : Q x e) (ye : Q y e)
    (v : Bridge Q Q V) (xa : V x a) (ea : Aligned Q e a)
    (yb : V y b) (eb : Aligned Q e b) : SameRow Q x y := by
  obtain ⟨w,ew⟩ := v.left e
  have aw := (v.edge xa ew).mp xe
  have bw := (v.edge yb ew).mp ye
  apply (ir_push_row v xa yb).mpr
  rcases pmv_cover (still_weak_axis r) ea with oa|⟨_,_,p,h⟩
  · rcases pmv_cover (still_weak_axis r) eb with ob|⟨_,_,p,h⟩
    · exact fun t => (oa t).symm.trans (ob t)
    exact ge_touch ((p.1.2.2 h a).mp (total_aligned_flip ea)) aw bw
  exact ge_touch (total_aligned_flip ((p.1.2.2 h b).mp (total_aligned_flip eb))) aw bw

theorem still_weak_supply (h : still_weak Q e o M) :
    ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ pj_axis Q e o ∧
      (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
      (∀ x y u v, M x u → M y v → Q x e → Q y e →
        sx_quiet Q f u → sx_quiet Q f v → SameRow Q x y) ∧
      ∀ x y, sx_quiet Q e x → sx_quiet Q f x →
        sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
  obtain ⟨sym,step,f,D,q,d,r,turn⟩ := h
  have out := ge_off sym (pmv_live d (pmx_live sym step)) q
  have upgrade : ∀ V a b, pmv_turn Q V a b → Bridge Q Q V :=
    fun _ _ _ => pmv_bridge sym (still_weak_axis r) out
  have v := upgrade D f e d
  have loc : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
    intro x xe
    obtain ⟨u,xu⟩ := step.1.1 x
    obtain ⟨a,V,k,ea,_⟩ := turn x u xu xe
    exact ⟨a,V,upgrade V x a k,k.1,ea⟩
  have proj : ∀ x y u v, M x u → M y v → Q x e → Q y e →
      sx_quiet Q f u → sx_quiet Q f v → SameRow Q x y := by
    intro x y u w xu yw xe ye fu fw
    obtain ⟨a,V,k,ea,s⟩ := turn x u xu xe
    obtain ⟨b,l,eb⟩ := s fu y w yw ye fw
    exact still_weak_project r xe ye (upgrade _ _ _ k) k.1 ea l.1 eb
  have joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x →
      sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
    intro x y ex fx ey fy
    obtain ⟨a,ax⟩ := step.1.2.1 x
    obtain ⟨b,by'⟩ := step.1.2.1 y
    have contact := (pmx_contact sym step q).2
    exact pmx_row sym step.1 ax by'
      (proj a b x y ax by' ((contact _ _ ax).mpr ex) ((contact _ _ by').mpr ey) fx fy)
  exact ⟨f,D,q,v,d.1,r,loc,proj,joint⟩

/-- Forward-only displacement and the single joint silence class
already exclude a reference direction with just one reading besides silence. -/
theorem still_weak_partial (h : still_weak Q e o M) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a := by
  have sym := h.1
  have step := h.2.1
  obtain ⟨f,D,q,v,fe,_,loc,_,joint⟩ := still_weak_supply h
  intro axes
  apply pmx_fixed sym step loc q joint axes
  intro fixed
  have ne := pmx_live sym step
  have line (z : X) (rz : Radial Q e z) : z=e := by
    obtain ⟨_,_,p,ez⟩ := axes _ rz
    exact (rz.resolve_right (fun h => ne fun t et =>
      h ⟨t,et,(fixed _ _ p _ ez t).mp et⟩)).symm
  have row (z : X) (al : Aligned Q e z) : SameRow Q e z := by
    obtain ⟨b,rb,r⟩ := al
    exact line _ rb ▸ r
  have weak := lc_weak sym axes loc
  have back := lc_reverse sym axes weak q
  have pt : ¬¬ ∃ y, sx_quiet Q e y ∧ sx_quiet Q f y := by
    intro bad
    obtain ⟨a,r,ea⟩ := (pmx_decide sym step q e).resolve_right (fun s => bad ⟨e,s,back⟩)
    have off : ¬ Aligned Q e f := fun al =>
      lc_along sym axes weak (total_aligned_flip al) q a r ea
    have fa := lc_along sym axes weak (show Aligned Q e a from ⟨a,r,fun _ => Iff.rfl⟩) back
    exact pmx_common sym step weak axes q off (sym _ _ ea) fa (fun y ey fy => bad ⟨y,ey,fy⟩)
  apply pt
  rintro ⟨z,ez,fz⟩
  apply weak z
  rintro ⟨a,B,b,za,ea⟩
  have toE {T : X → X → Prop} {x a : X} (t : Bridge Q Q T)
      (xa : T x a) (ea : Aligned Q e a) : ∃ S, Bridge Q Q S ∧ S x e := by
    obtain ⟨S,s,fill⟩ := ex_bridge sym t
    exact ⟨S,s,fill x a e xa (fun i => (row a ea i).symm)⟩
  have mid {w} (we : Q w e) : ∃ S, Bridge Q Q S ∧ S w e := by
    obtain ⟨a,T,t,wa,ea⟩ := loc w we
    exact toE t wa ea
  have all : ∀ x, ∃ T, Bridge Q Q T ∧ T x e := by
    intro x
    rcases pmx_decide sym step q x with ⟨k,rk,xk⟩|qx
    · exact mid (line _ rk ▸ xk)
    obtain ⟨y,xy⟩ := v.left x
    rcases pmx_decide sym step q y with ⟨k,rk,yk⟩|qy
    · obtain ⟨S,s,ye⟩ := mid (line _ rk ▸ yk)
      exact ⟨_,rr_compose v s,y,xy,ye⟩
    have eq := joint z x ez fz qx (rr_quiet v.flip fe xy qy)
    obtain ⟨S,s,ze⟩ := toE b za ea
    obtain ⟨T,t,fill⟩ := ex_bridge sym s.flip
    exact ⟨Reverse T,t.flip,fill e z x ze eq⟩
  have test : pmr_binary Q e := by
    obtain ⟨i,ie⟩ := (pmx_contact sym step q).1
    refine ⟨fun i ri => row i ⟨_,ri,fun _ => Iff.rfl⟩,⟨i,f,ie,q e (.inl rfl)⟩,?_⟩
    intro w
    rcases pmx_decide sym step q w with ⟨k,rk,wk⟩|off
    · exact .inl (line _ rk ▸ wk)
    exact .inr (off e (.inl rfl))
  have bin (x : X) : pmr_binary Q x := by
    obtain ⟨T,t,xe⟩ := all x
    exact pmr_bridge test t xe
  apply pmr_independent sym step q bin all joint ez fz
  rintro ⟨W,w,l⟩
  exact cpx_partial sym ⟨pmr_parallel sym bin step.1,step.2⟩ loc q v fe
    (fun _ _ => pmr_binary_project sym step q bin joint w l) axes

theorem still_weak_exception (h : still_weak Q e o M) :
    e≠o ∧ (¬ ∃ z, Q e z ∧ Q o z) ∧ (¬ ∃ P R, sc_pair Q P R ∧ P e o) ∧
    rb_still Q o := by
  apply cf_exception (still_weak_partial h)
  obtain ⟨_,_,_,_,_,_,r,_⟩ := h
  exact fun a ra => (r a ra).imp id And.left

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
