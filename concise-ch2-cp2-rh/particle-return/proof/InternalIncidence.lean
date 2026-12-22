import InternalReturnMotion

set_option autoImplicit false
set_option genInjectivity false

-- RHLiftProxy
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The preimage of k sees f. It is silent in the entire direction
    of k because every relevant test is reached by a paired change. -/
theorem lift_partner (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (ke : Q k e) :
    ∃ u, Q u f ∧ sx_quiet Q k u := by
  obtain ⟨u,uk⟩ := rot.1.right k
  refine ⟨u,(rot.1.edge uk fe).mpr ke,?_⟩
  intro t kt ut
  obtain ⟨_,_,p,h⟩ := early_line_motion sym loop zero rot fe run cover ke (rw_align kt)
    (fun z => z u (sym _ _ ut))
  obtain ⟨j,ju⟩ := p.2.1.2.1 u
  have jk := (sc_swap sym p).2.2 ju h |>.mpr ut
  exact rot.2 u k uk j (total_aligned_flip ((p.2.1.2.2 ju u).mpr am_unit)) jk


/-- Match any transverse reading by a row silent at k. No reading
    of the pair (k,y) is necessary to do this. -/
theorem lift_silent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (project : ∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a) (ke : Q k e) (y : X) :
    ∃ r, Same Q f r y ∧ Same Q k r o := by
  obtain ⟨b,fb,yb⟩ := lift_at_other sym rot fe project y
  have by' := (frame_directional sym).mp yb
  rcases lift_other sym loop run rot fe fb with z|⟨_,_,p,h⟩
  · exact ⟨o,fun t ft => ⟨fun q => (zero t q).elim,fun q => (z t ((by' t ft).mp q)).elim⟩,
      fun _ _ => Iff.rfl⟩
  obtain ⟨u,uf,quiet⟩ := lift_partner sym loop run rot fe zero cover ke
  obtain ⟨r,ur⟩ := p.1.1 u
  have rb := hs_pair_same sym (rb_shift_back p) ur h
    (rb_shift_meet sym uf ((rot.1.edge fe fe).mpr loop))
  have miss := oc_quiet sym p ur quiet
  exact ⟨r,fun t ft => (rb t ft).trans (by' t ft).symm,
    fun t kt => ⟨fun h => (miss t kt h).elim,fun h => (zero t h).elim⟩⟩


/-- Move a silent row onto the requested row by changing its first
    reading. The blank moves along the unit axis. Their agreement at
    k survives, supplying the requested representative on that axis. -/
theorem lift_proxy (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ∀ k, Q k e → ∀ y, ∃ a, Aligned Q e a ∧ Same Q k y a := by
  obtain ⟨o,zero,oe⟩ := lift_blank sym loop run rot fe eq
  have cover := lift_cover sym loop run rot fe eq
  have travel := lift_travel sym loop run rot fe zero cover (lift_step sym eq) oe
  have project := lift_at_mark eq
  intro k ke y
  obtain ⟨r,ry,ro⟩ := lift_silent sym loop run rot fe zero cover project ke y
  obtain ⟨a,ea,ra⟩ := project r
  obtain ⟨b,eb,yb⟩ := project y
  obtain ⟨_,move,ab⟩ := travel a b (frame_direction.mp ea) (frame_direction.mp eb)
  obtain ⟨u,ru⟩ := move.1 r
  obtain ⟨v,ov⟩ := move.1 o
  have ub := (frame_directional sym).mpr (move.2.1 (fun z => z e loop) ru ab
    ((frame_directional sym).mp ra))
  have same : Same Q f u y := fun t ft => (move.2.2 ru t ft).symm.trans (ry t ft)
  have row := lift_two_axes eq u y
    (fun t et => (ub t et).trans (yb t et).symm) ((frame_directional sym).mpr same)
  have ev := (cover v).resolve_left (fun ⟨t,ft,vt⟩ => zero t ((move.2.2 ov t ft).mpr vt))
  have uv := move.2.1 (fun z => z e ke) ru ov ro
  exact ⟨v,ev,fun t kt => (row t).symm.trans (uv t kt)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLiftDetect
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A representative on the unit axis gives either an actual hit
    or a proof that no paired change can give a hit. -/
theorem lift_decide_unit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (proxy : ∀ k, Q k e → ∀ y, ∃ a, Aligned Q e a ∧ Same Q k y a)
    (ke : Q k e) (y : X) : (∃ H G i, sc_pair Q H G ∧ H k i ∧ Q i y) ∨
      (∀ H G i, sc_pair Q H G → H k i → ¬ Q i y) := by
  obtain ⟨a,ea,ya⟩ := proxy k ke y
  rcases contact_reach sym loop run ea with z|⟨_,_,p,h⟩
  · right
    intro H G i q ki iy
    exact z i (((frame_directional sym).mpr ya i
      (frame_direction.mpr (q.1.aligned ki))).mp (sym _ _ iy))
  obtain ⟨i,ki⟩ := p.2.1.1 k
  have ai := (p.2.2 h ki).mp (sym _ _ ke)
  have yi := ((frame_directional sym).mpr ya i
    (frame_direction.mpr (p.2.1.aligned ki))).mpr ai
  exact .inl ⟨_,_,i,sc_swap sym p,ki,sym _ _ yi⟩


/-- Moving along the direction does not change detectability. -/
theorem lift_decide_along (p : sc_pair Q A B) (uk : A u k)
    (h : (∃ H G i, sc_pair Q H G ∧ H u i ∧ Q i y) ∨
      (∀ H G i, sc_pair Q H G → H u i → ¬ Q i y)) :
    (∃ H G i, sc_pair Q H G ∧ H k i ∧ Q i y) ∨
      (∀ H G i, sc_pair Q H G → H k i → ¬ Q i y) := by
  rcases h with ⟨_,_,i,q,ui,iy⟩|miss
  · exact .inl ⟨_,_,i,sc_join (rb_shift_back p) q,⟨u,uk,ui⟩,iy⟩
  exact .inr fun _ _ i q ki => miss _ _ i (sc_join p q) ⟨k,uk,ki⟩


/-- Both alternatives transport through the perpendicular motion.
    No identification of the labels on the two axes is used. -/
theorem lift_decide_across (rot : hs_perp_motion Q R) (ku : R k u) (yv : R y v)
    (h : (∃ H G i, sc_pair Q H G ∧ H u i ∧ Q i v) ∨
      (∀ H G i, sc_pair Q H G → H u i → ¬ Q i v)) :
    (∃ H G i, sc_pair Q H G ∧ H k i ∧ Q i y) ∨
      (∀ H G i, sc_pair Q H G → H k i → ¬ Q i y) := by
  rcases h with ⟨_,_,i,q,ui,iv⟩|miss
  · obtain ⟨t,ti⟩ := rot.1.right i
    exact .inl ⟨_,_,t,ir_pair rot.1.flip q,⟨u,i,ku,ti,ui⟩,(rot.1.edge ti yv).mpr iv⟩
  right
  intro H G i q ki iy
  obtain ⟨t,it⟩ := rot.1.left i
  exact miss _ _ t (ir_pair rot.1 q) ⟨k,i,ku,it,ki⟩ ((rot.1.edge it yv).mp iy)


/-- The two available directions suffice to decide detectability
    everywhere. A point off the first axis has a transverse contact. -/
theorem lift_decide_cell (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (k y : X) :
    (∃ H G i, sc_pair Q H G ∧ H k i ∧ Q i y) ∨
      (∀ H G i, sc_pair Q H G → H k i → ¬ Q i y) := by
  have decideAt {b : X} (h : Q b e) := lift_decide_unit sym loop run (lift_proxy sym loop run rot fe eq) h
  rcases lift_cover sym loop run rot fe eq k with ⟨t,ft,kt⟩|ek
  · obtain ⟨_,_,p,h⟩ := (lift_other sym loop run rot fe
      (frame_direction.mpr (rw_align ft))).resolve_left (fun z => z k (sym _ _ kt))
    obtain ⟨a,ak⟩ := p.2.1.2.1 k
    have af := (sc_swap sym p).2.2 ak h |>.mpr kt
    obtain ⟨u,au⟩ := rot.1.left a
    obtain ⟨v,yv⟩ := rot.1.left y
    exact lift_decide_along (sc_swap sym p) ak (lift_decide_across rot au yv
      (decideAt ((rot.1.edge au fe).mp af) v))
  rcases contact_reach sym loop run ek with z|⟨_,_,p,h⟩
  · exact .inr fun _ _ _ q ki => (sc_origin q ki).mp z y
  exact lift_decide_along p h (decideAt loop y)


/-- Full opposite return with no projection assumption and no
    identification of a point by its own reading. -/
theorem lift_whole (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) : WholeReading Q e := by
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  obtain ⟨o,zero,_⟩ := lift_blank sym loop run rot fe eq
  refine (raw_whole sym loop).mpr ⟨run,?_⟩
  intro k y
  rcases lift_decide_cell sym loop run rot fe eq k y with ⟨_,_,_,p,h,hit⟩|miss
  · exact lift_detect sym loop off run p h hit
  exact ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ _ p i j ki _ =>
    ⟨fun iy => (miss _ _ i (repeat_paired.mp p) ki iy).elim,
     fun jo => (zero j (sym _ _ jo)).elim⟩,.inl zero⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLiftColumn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A single column suffices. No need to ask for a successful test,
    only to rule out total silence there. -/
theorem lift_column_cycle (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (column : ∀ k, Q k e → ¬ (∀ t, Contact.A Q k t → ¬ Q k t)) :
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧ (∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) := by
  have whole := lift_whole sym loop run rot fe eq
  have step := lift_step sym eq
  have cover := lift_cover sym loop run rot fe eq
  obtain ⟨o,zero,oe⟩ := lift_blank sym loop run rot fe eq
  obtain ⟨_,d,de,df,_⟩ := step.1 e
  have slide := local_slide sym loop zero rot fe whole cover step oe
  refine ⟨(early_cycle sym loop zero rot fe whole cover (lift_two_axes eq) slide
    ⟨e,oe,am_refl⟩).mp ?_,_,d,step,⟨d,de,df,local_hit sym loop zero rot fe de df⟩,de⟩
  intro x a xe read blank
  have same := (frame_directional sym).mpr (early_diag_silent sym loop blank rot fe run cover xe read)
  exact column x xe (fun t xt hit => blank t ((same t xt).mp hit))


/-- Forward route from the tests on directions and readings. No
    global projection, chart or common-contact witness is an input. -/
theorem lift_column (rest : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (column : ∀ k, Q k e → ¬ (∀ t, Contact.A Q k t → ¬ Q k t)) : DirectionTests Q e := by
  obtain ⟨sym,loop,roots,_,f,rot,fe,eq⟩ := rest
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  have whole := lift_whole sym loop run rot fe eq
  obtain ⟨cycle,_,_,m,fy,ye⟩ := lift_column_cycle sym loop run rot fe eq column
  obtain ⟨sep,move⟩ := early_orbit loop cycle
  obtain ⟨j,ej⟩ := rot.1.left e
  exact early_recover sym loop whole (contact_transport rot.1) fe ej ((rot.1.edge ej ej).mp loop)
    (fun x u xu y yx => rot.2 x u xu y (frame_direction.mp yx)) (lift_two_axes eq)
    m fy ye sep move

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLiftCriterion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- One application of (6), with its first input fixed at the unit,
    supplies the internal contact. -/
theorem lift_unit_contact (sym : ∀ x y, Q x y → Q y x)
    (equal : ∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) :
    ∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t := by
  intro k ke
  obtain ⟨a,ka,_,ak⟩ := (equal e k).mp (sym _ _ ke)
  exact ⟨a,ka,sym _ _ ak⟩


/-- Recover each test separately, starting at the earlier solved pair. -/
theorem lift_necessary (h : DirectionTests Q e) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  obtain ⟨sym,loop,whole,R,S,f,_,tr,fe,ej,jj,quiet,both,move,_⟩ := raw_criterion.mp h
  have off : ¬ ∀ t, Contact.A Q e t := fun all => quiet f e fe e (all f) loop
  have run := ((raw_whole sym loop).mp whole).1
  have rot := contact_perp sym loop off run tr ej jj quiet
  have col := lift_unit_contact (e:=e) sym (self_contact_iff.mpr (fun x k _ => self_project h k x))
  exact ⟨sym,loop,col,(lift_square sym loop off).mp run,R,f,rot,fe,
    lift_from_motion sym loop whole rot fe (self_witness w).1 both move⟩


/-- The full criterion has no reading predicate, universal projection,
    prescribed cycle, chart, common-contact witness or chosen arithmetic. -/
theorem lift_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v := by
  refine ⟨fun sol => lift_necessary (contact_direction_iff.mpr sol),?_⟩
  rintro ⟨sym,loop,col,rest⟩
  exact contact_direction_iff.mp (lift_column ⟨sym,loop,rest⟩ (fun k ke miss => by
    obtain ⟨t,kt,hit⟩ := col k ke
    exact miss t kt hit))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinTest
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Compare x,u at the marks s,t. A normalized comparison uses a
    contact p of s and a contact q of t with q silent on p's direction.
    This is a predicate on two points. It has no motion parameter. -/
def TurnAt (Q : X → X → Prop) (s t x u : X) :=
  sx_quiet Q x u ∧
  (sx_quiet Q t u → sx_quiet Q s x) ∧
  ∀ p q, Q p s → Q q t → sx_quiet Q p q → Contact.Match Q u q p x


/-- Taking the marks themselves as the normalized pair gives
    the comparison at the marks. -/
theorem spin_reference (ss : Q s s) (tt : Q t t) (st : sx_quiet Q s t)
    (xu : TurnAt Q s t x u) : Contact.Match Q u t s x :=
  xu.2.2 s t ss tt st


/-- At the identity change of names the mark test is an ordinary
    equality of contact answers. -/
theorem spin_mark (sym : ∀ x y, Q x y → Q y x)
    (ss : Q s s) (tt : Q t t) (st : sx_quiet Q s t)
    (xu : TurnAt Q s t x u) : Q x s ↔ Q u t := by
  have m := spin_reference ss tt st xu Eq Eq (repeat_paired.mpr (sc_refl Q)) u s rfl rfl
  exact (Iff.intro (sym x s) (sym s x)).trans m.symm


/-- A paired change transports a silent comparison to a silent one,
    with the inverse partner on the second argument. -/
theorem spin_silent (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H G)
    (yp : H y a) (bv : G b v) (silent : sx_quiet Q y v) : sx_quiet Q a b := by
  intro z az bz
  obtain ⟨w,wz⟩ := p.1.1 z
  have za := total_aligned_flip (rw_align az)
  have yw := (p.1.2.2 wz y).mp
    (total_aligned_flip ((p.1.2.2 yp z).mpr za))
  have wb := (p.2.2 wz bv).mp (sym _ _ bz)
  obtain ⟨i,yi,vi⟩ := rw_hit sym (rw_line.mpr yw) (sym _ _ wb)
  exact silent i yi vi


/-- If a paired change of y contacts the first mark, the two
    pointwise tests force the entire contact comparison of x,y. -/
theorem spin_edge (sym : ∀ x y, Q x y → Q y x)
    (ss : Q s s) (tt : Q t t) (st : sx_quiet Q s t)
    (xu : TurnAt Q s t x u) (yv : TurnAt Q s t y v)
    (hit : ∃ H G i, sc_pair Q H G ∧ H y i ∧ Q i s) : Q x y ↔ Q u v := by
  obtain ⟨H,G,p,h,yp,ps⟩ := hit
  obtain ⟨q,qv⟩ := h.2.1.2.1 v
  obtain ⟨b,bs⟩ := h.2.1.2.1 s
  have inv := repeat_paired.mpr (rb_shift_back (sc_swap sym h))
  have by' := sym _ _ ((h.2.2 yp bs).mpr ps)
  have qt := (spin_reference ss tt st yv _ _ inv q b qv bs).mpr by'
  have m := xu.2.2 p q ps qt (spin_silent sym h yp qv yv.1)
  obtain ⟨i,iu⟩ := h.1.2.1 u
  have read := m _ _ (repeat_paired.mpr (rb_shift_back h)) i y iu yp
  exact (Iff.intro (sym x y) (sym y x)).trans (read.symm.trans (h.2.2 iu qv))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinAxes
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A silent reading is equivalently silence on all names of (4). -/
theorem spin_quiet (sym : ∀ x y, Q x y → Q y x) :
    sx_quiet Q k x ↔ ∀ t, Contact.A Q k t → ¬ Q x t := by
  refine ⟨?_,fun h t kt => h t (frame_direction.mpr (rw_align kt))⟩
  intro quiet t kt xt
  obtain ⟨a,ka,xa⟩ := rw_hit sym (rw_line.mpr (frame_direction.mp kt)) xt
  exact quiet a ka xa


/-- Silence of e on the second axis implies the reciprocal silence.
    Move any live test on the first axis back to e. -/
theorem spin_reciprocal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e) : sx_quiet Q e f := by
  intro t et ft
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align et)).resolve_left
    (fun z => z f (sym _ _ ft))
  obtain ⟨b,bf⟩ := p.2.1.2.1 f
  exact (spin_quiet sym).mp fe b (frame_direction.mpr ((p.2.1.2.2 bf f).mpr am_unit))
    ((p.2.2 h bf).mpr (sym _ _ ft))


/-- The first projection of f is blank. The blank evaluates to e.
    The construction uses no perpendicular motion. -/
theorem spin_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (fe : sx_quiet Q f e) :
    ∃ o, Origin Q o ∧ LocalStep Q e f o e := by
  obtain ⟨o,eo,fo⟩ := lift_at_mark eq f
  have quiet := (spin_quiet sym).mp (spin_reciprocal sym loop run fe)
  have zero : Origin Q o := by
    rcases contact_reach sym loop run (frame_direction.mp eo) with z|⟨_,_,p,h⟩
    · exact z
    obtain ⟨v,ev⟩ := p.2.1.1 e
    have a := frame_direction.mpr ((p.2.1.2.2 ev e).mp am_unit)
    exact (quiet v a ((fo v a).mpr ((p.2.2 h ev).mp loop))).elim
  have oe : Contact.Agree Q f o e := fun t ft =>
    ⟨fun q => (zero t q).elim,fun q => ((spin_quiet sym).mp fe t ft q).elim⟩
  obtain ⟨_,d,de,df,_⟩ := (lift_equality.mp eq).1 e
  exact ⟨o,zero,d,de,df,oe,o,o,e,e,eo,(fun _ _ => Iff.rfl),
    .inr (fun ⟨t,_,ot⟩ => zero t ot),(fun _ _ => Iff.rfl),loop,oe,
    .inl (fun _ => Iff.rfl),(fun _ _ => Iff.rfl),(fun _ _ => Iff.rfl)⟩


/-- Two readings separate rows. The only rows silent in direction f
    are those on the first axis. -/
theorem spin_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (fe : sx_quiet Q f e) :
    sx_quiet Q f x ↔ Contact.A Q e x := by
  have all (a : X) (ea : Contact.A Q e a) : sx_quiet Q f a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
    · exact fun t _ => z t
    exact oc_quiet sym p h fe
  refine ⟨?_,all x⟩
  intro miss
  obtain ⟨a,ea,xa⟩ := lift_at_mark eq x
  have same : Same Q f a x := fun t ft =>
    ⟨fun h => (all a ea t ft h).elim,fun h => (miss t ft h).elim⟩
  have row := lift_two_axes eq a x (fun t et => (xa t et).symm) ((frame_directional sym).mpr same)
  exact frame_direction.mpr (am_along (frame_direction.mp ea) row)


/-- A name passing the first test transfers a positive unit-axis
    reading to the other axis. For a silent reading use reflection
    of silence. Only the first test at x is needed. -/
theorem spin_visible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (ff : Q f f) (fe : sx_quiet Q f e)
    (xu : TurnAt Q f e x u) :
    sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (lift_at_mark eq) u with z|⟨t,et,ut⟩
  · exact .inl (xu.2.1 z)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z u (sym _ _ ut))
  obtain ⟨i,xi⟩ := p.1.1 x
  have m := raw_transpose sym (spin_reference ff loop fe xu)
  exact .inr ⟨_,_,i,p,xi,(m _ _ (repeat_paired.mpr p) t i h xi).mp (sym _ _ ut)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinEdge
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Each test in the second direction is blank or reached by a
    paired change. No square or transitivity test at f is supplied. -/
theorem spin_reach (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t := by
  intro t ft
  obtain ⟨u,tu⟩ := one t
  rcases spin_visible sym loop run eq ff fe tu with miss|⟨_,_,i,p,h,hit⟩
  · have et := (spin_axis sym loop run eq fe).mp miss
    rcases contact_reach sym loop run (frame_direction.mp et) with z|⟨_,_,p,h⟩
    · exact .inl z
    have af := (p.1.2.2 h f).mpr (frame_direction.mp ft)
    exact ((spin_quiet sym).mp fe e (frame_direction.mpr af) loop).elim
  have fi := (p.1.2.2 h f).mp (frame_direction.mp ft)
  have row := ge_touch (total_aligned_flip fi) hit ff
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact .inr ⟨_,_,rb_shift_back q,sat _ _ _ h row⟩


/-- The second mark for the next test is supplied by evaluation of e.
    No initial rule assigns it a partner. -/
theorem spin_next (loop : Q e e)
    (total : ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x) :
    ∃ j, TurnAt Q f e e j ∧ Q j j ∧
      ∀ x, ∃ u, TurnAt Q f e x u ∧ Contact.Match Q u j e x := by
  obtain ⟨j,ej,more⟩ := total e
  refine ⟨j,ej,(more j ej Eq Eq (repeat_paired.mpr (sc_refl Q)) j e rfl rfl).mpr loop,?_⟩
  intro x
  obtain ⟨u,xu,all⟩ := total x
  exact ⟨u,xu,all j ej⟩


/-- At f the answering row is exactly the row of the unit. -/
theorem spin_unit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e) (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (fu : TurnAt Q f e f u) : Contact.Row Q u e := by
  have ue := (spin_mark sym ff loop fe fu).mp ff
  have quiet : Same Q f u e := fun t ft =>
    ⟨fun h => (fu.1 t ft h).elim,fun h => (fe t ft h).elim⟩
  exact lift_two_axes eq u e ((frame_directional sym).mpr (rb_shift_meet sym ue loop))
    ((frame_directional sym).mpr quiet)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinNames
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- With access to every nonblank test on an axis, matching all
    changes of name is precisely directional agreement. -/
theorem spin_agree (sym : ∀ x y, Q x y → Q y x)
    (reach : ∀ t, Contact.A Q k t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H k t) :
    Contact.Match Q k x k y ↔ Contact.Agree Q k x y := by
  constructor
  · intro m t kt
    rcases reach t kt with z|⟨_,_,p,h⟩
    · exact ⟨fun q => (z x (sym _ _ q)).elim,fun q => (z y (sym _ _ q)).elim⟩
    have eq := m _ _ (repeat_paired.mpr p) t t h h
    exact ⟨fun q => sym _ _ (eq.mp (sym _ _ q)),fun q => sym _ _ (eq.mpr (sym _ _ q))⟩
  intro eq H G p i j ki kj
  have a := (p.1.2.2 ki k).mp (.inl (fun _ => Iff.rfl))
  have row := sc_row (repeat_paired.mp p) ki kj y
  exact Iff.trans ⟨fun ix => sym _ _ ((eq i a).mp (sym _ _ ix)),
    fun iy => sym _ _ ((eq i a).mpr (sym _ _ iy))⟩ row


/-- Read u against t and name the result on the axis of s.
    Pull a successful comparison and a unit comparison back through
    the same change. A silent reading is named by a blank. -/
theorem spin_name (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (run : Contact.Reproduce Q e)
    (zero : Origin Q o) (ss : Q s s)
    (read : sx_quiet Q t u ∨ ∃ H G i, sc_pair Q H G ∧ H t i ∧ Q u i) :
    ∃ a, Contact.A Q s a ∧ Contact.Match Q u t s a := by
  rcases read with silent|⟨_,_,i,p,ti,ui⟩
  · refine ⟨o,.inr (fun ⟨b,_,ob⟩ => zero b ob),raw_transpose sym ?_⟩
    intro A B q i j ti oj
    have z := (sc_origin (repeat_paired.mp q) oj).mp zero
    exact ⟨fun iu => ((spin_quiet sym).mp silent i
      ((q.1.2.2 ti t).mp (.inl (fun _ => Iff.rfl))) (sym _ _ iu)).elim,fun h => (z s h).elim⟩
  obtain ⟨a,as'⟩ := p.1.2.1 s
  have m := raw_chain ((lift_contact sym loop off run).mp ui)
    (raw_flip ((lift_contact sym loop off run).mp ss))
  exact ⟨a,frame_direction.mpr ((p.1.2.2 as' s).mpr am_unit),
    raw_second m (sc_swap sym p) ti as'⟩


/-- Naming still works with t any live name reached from k. -/
theorem spin_names (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (run : Contact.Reproduce Q e)
    (zero : Origin Q o) (ss : Q s s) (kk : Q k k)
    (reach : ∀ t, Contact.A Q k t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H k t)
    (project : ∀ x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (p : sc_pair Q H G) (kt : H k t) :
    ∀ u, ∃ a, Contact.A Q s a ∧ Contact.Match Q u t s a := by
  intro u
  apply spin_name sym loop off run zero ss
  rcases lift_split kk reach project u with miss|⟨i,ki,ui⟩
  · exact .inl ((spin_quiet sym).mpr fun b tb =>
      (spin_quiet sym).mp miss b (local_incidence (frame_direction.mpr
        ((p.1.2.2 kt b).mpr (total_aligned_flip (frame_direction.mp tb))))))
  obtain ⟨_,_,q,h⟩ := (reach i ki).resolve_left (fun z => z u (sym _ _ ui))
  exact .inr ⟨_,_,i,sc_join (rb_shift_back p) q,⟨k,kt,h⟩,ui⟩


/-- The first mark comparison gives a projection onto the second
    direction, without pulling through a pre-existing motion. -/
theorem spin_project (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (names : ∀ u, ∃ a, Contact.A Q f a ∧ Contact.Match Q u e f a)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b := by
  intro x
  obtain ⟨u,xu⟩ := one x
  obtain ⟨a,fa,m⟩ := names u
  exact ⟨a,fa,(spin_agree sym reach).mp (raw_chain (raw_flip (spin_reference ff loop fe xu)) m)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinPlace
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- All names of the second direction are silent at the first. -/
theorem spin_other_quiet (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t) (fb : Contact.A Q f b) : sx_quiet Q e b := by
  rcases reach b fb with z|⟨_,_,p,h⟩
  · exact fun t _ => z t
  exact oc_quiet sym p h (spin_reciprocal sym loop run fe)


/-- A point silent along e agrees everywhere with its projection onto f. -/
theorem spin_other_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (fe : sx_quiet Q f e)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (project : ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b)
    (ej : sx_quiet Q e j) : Contact.A Q f j := by
  obtain ⟨b,fb,jb⟩ := project j
  have z := spin_other_quiet sym loop run fe reach fb
  have eq' : Same Q e b j := fun t et =>
    ⟨fun h => (z t et h).elim,fun h => (ej t et h).elim⟩
  have row := lift_two_axes eq b j ((frame_directional sym).mpr eq') (fun t ft => (jb t ft).symm)
  exact frame_direction.mpr (am_along (frame_direction.mp fb) row)


/-- Prescribe the first and second directional readings independently.
    Apply a forward change to b which carries the blank to a. -/
theorem spin_place (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (fe : sx_quiet Q f e)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) :
    ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b := by
  obtain ⟨o,zero,oe⟩ := spin_blank sym loop run eq fe
  obtain ⟨_,m,oa⟩ := lift_leave sym loop run zero (lift_step sym eq) oe (frame_direction.mp ea)
  obtain ⟨x,bx⟩ := m.1 b
  have z := spin_other_quiet sym loop run fe reach fb
  have bo : Same Q e b o := fun t et =>
    ⟨fun h => (z t et h).elim,fun h => (zero t h).elim⟩
  exact ⟨x,(frame_directional sym).mpr (m.2.1 (fun h => h e loop) bx oa bo),
    (frame_directional sym).mpr (fun t ft => (m.2.2 bx t ft).symm)⟩


/-- Matching at e and at the next mark determines the entire row.
    Thus there is at most one answer, allowing several names per row. -/
theorem spin_unique (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (p : sc_pair Q H G) (fj : H f j)
    (first : Contact.Match Q u e v e) (second : Contact.Match Q u j v j) :
    Contact.Row Q u v := by
  have reachJ : ∀ t, Contact.A Q j t → Origin Q t ∨ ∃ A B, sc_pair Q A B ∧ A j t := by
    intro t jt
    have ft := local_incidence (frame_direction.mpr
      ((p.1.2.2 fj t).mpr (total_aligned_flip (frame_direction.mp jt))))
    rcases reach t ft with z|⟨_,_,q,h⟩
    · exact .inl z
    exact .inr ⟨_,_,sc_join (rb_shift_back p) q,f,fj,h⟩
  have j' := (spin_agree sym reachJ).mp (raw_transpose sym second)
  have f' := rsl_read sym (rb_shift_back p) fj ((frame_directional sym).mp j')
  exact lift_two_axes eq u v (raw_agree sym loop run (raw_transpose sym first))
    ((frame_directional sym).mpr f')

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinOnto
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Compute the two naming operations from the first mark and the
    single further mark supplied by evaluating e. -/
theorem spin_basis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (total : ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x) :
    (∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t) ∧
    (∀ u, ∃ a, Contact.A Q f a ∧ Contact.Match Q u e f a) ∧
    ∃ j H G, TurnAt Q f e e j ∧ Q j j ∧ sc_pair Q H G ∧ H f j ∧
      (∀ u, ∃ a, Contact.A Q e a ∧ Contact.Match Q u j e a) := by
  obtain ⟨o,zero,_⟩ := spin_blank sym loop run eq fe
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have one : ∀ x, ∃ u, TurnAt Q f e x u := fun x =>
    (total x).imp (fun _ h => h.1)
  have reach := spin_reach sym loop run ff fe eq one
  have first := spin_names sym loop off run zero ff loop
    (fun t et => contact_reach sym loop run (frame_direction.mp et))
    (lift_at_mark eq) (sc_refl Q) (t:=e) rfl
  have proj := spin_project sym loop ff fe reach first one
  obtain ⟨j,ej,jj,_⟩ := spin_next loop total
  have f' := spin_other_axis sym loop run eq fe reach proj ej.1
  obtain ⟨_,_,p,fj⟩ := (reach j f').resolve_left (fun z => z j jj)
  exact ⟨reach,first,j,_,_,ej,jj,p,fj,spin_names sym loop off run zero loop ff reach proj p fj⟩


/-- A comparison test respects replacement by the same row. -/
theorem spin_change (uv : Contact.Row Q u v) (m : Contact.Match Q u a b x) :
    Contact.Match Q v a b x := by
  intro A B p i j vi bj
  obtain ⟨w,uw⟩ := p.1.1 u
  have wi := rw_pair_congr (repeat_paired.mp p) uw vi uv
  exact (wi a).symm.trans (m A B p w j uw bj)


/-- Names of the same output row are interchangeable at the tests. -/
theorem spin_rename (xu : TurnAt Q s t x u) (uv : Contact.Row Q u v) :
    TurnAt Q s t x v := by
  exact ⟨fun i xi vi => xu.1 i xi ((uv i).mpr vi),
    fun tv => xu.2.1 (fun i ti ui => tv i ti ((uv i).mp ui)),
    fun p q ps qt pq => spin_change uv (xu.2.2 p q ps qt pq)⟩


/-- Construct a predecessor of any requested row. Name its two
    readings, place the corresponding input, then use first and
    second comparisons to identify the output. -/
theorem spin_onto (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (total : ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x) :
    ∀ u, ∃ x, TurnAt Q f e x u ∧ ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x := by
  obtain ⟨reach,first,j,_,_,ej,_,p,fj,second⟩ := spin_basis sym loop run ff fe eq total
  intro u
  obtain ⟨b,fb,ub⟩ := first u
  obtain ⟨a,ea,ua⟩ := second u
  obtain ⟨x,xa,xb⟩ := spin_place sym loop run eq fe reach ea fb
  obtain ⟨v,xv,all⟩ := total x
  have m := (spin_agree sym reach).mpr xb
  have n := (spin_agree sym (fun t et => contact_reach sym loop run (frame_direction.mp et))).mpr xa
  have vu := spin_unique sym loop run eq reach p fj
    (raw_chain (spin_reference ff loop fe xv) (raw_chain m (raw_flip ub)))
    (raw_chain (all j ej) (raw_chain n (raw_flip ua)))
  exact ⟨x,spin_rename xv vu,fun k ek => spin_change vu (all k ek)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinAxisEdge
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- If y is silent along f, its answer is silent along e. This
    implication uses only paired reach at e and the comparison at f. -/
theorem spin_response (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (run : Contact.Reproduce Q e)
    (ff : Q f f) (fe : sx_quiet Q f e) (yv : TurnAt Q f e y v) (fy : sx_quiet Q f y) : sx_quiet Q e v := by
  intro t et vt
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align et)).resolve_left
    (fun z => z v (sym _ _ vt))
  obtain ⟨i,vi⟩ := p.2.1.2.1 v
  obtain ⟨b,fb⟩ := p.2.1.2.1 f
  have q := rb_shift_back (sc_swap sym p)
  have ie := (sc_swap sym p).2.2 vi h |>.mpr vt
  have by' := (spin_reference ff loop fe yv _ _ (repeat_paired.mpr q) i b vi fb).mp ie
  exact (spin_quiet sym).mp fy b (frame_direction.mpr (q.1.aligned fb)) (sym _ _ by')


/-- Off the first family of normalized tests, just one more
    comparison suffices. The partner of the scale taking e to y
    must take v to the row of j. -/
theorem spin_axis_edge (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (jj : Q j j) (p : sc_pair Q H G) (ey : H e y)
    (a : sc_pair Q A B) (fj : A f j) (fv : Contact.A Q f v)
    (xu : Contact.Match Q u j e x) (yv : Contact.Match Q v j e y) :
    Q x y ↔ Q u v := by
  obtain ⟨b,vb⟩ := p.2.1.1 v
  obtain ⟨c,ec⟩ := p.2.1.1 e
  have cy := sym _ _ ((p.2.2 ey ec).mp loop)
  have bj := (yv _ _ (repeat_paired.mpr (sc_swap sym p)) b c vb ec).mpr cy
  have fb := (p.2.1.2.2 vb f).mp (frame_direction.mp fv)
  have same := ge_touch ((a.1.2.2 fj b).mp (total_aligned_flip fb)) bj jj
  obtain ⟨i,ui⟩ := p.1.1 u
  have read := xu _ _ (repeat_paired.mpr p) i y ui ey
  exact (Iff.intro (sym x y) (sym y x)).trans
    (read.symm.trans ((rw_column sym same).symm.trans (p.2.2 ui vb).symm))


/-- The local tests at a single pair of marks and the one further
    reading force exact agreement on the whole table. -/
theorem spin_compare (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (total : ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x)
    (xu : TurnAt Q f e x u ∧ ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x)
    (yv : TurnAt Q f e y v ∧ ∀ j, TurnAt Q f e e j → Contact.Match Q v j e y) :
    Q x y ↔ Q u v := by
  rcases spin_visible sym loop run eq ff fe yv.1 with miss|hit
  · have ey := (spin_axis sym loop run eq fe).mp miss
    rcases contact_reach sym loop run (frame_direction.mp ey) with z|⟨_,_,p,h⟩
    · have blank : Origin Q v := fun t vt => (spin_quiet sym).mp yv.1.1 t
        (.inr (fun ⟨a,ya,_⟩ => z a ya)) vt
      exact ⟨fun q => (z x (sym _ _ q)).elim,fun q => (blank u (sym _ _ q)).elim⟩
    obtain ⟨reach,first,j,_,_,ej,jj,a,fj,_⟩ := spin_basis sym loop run ff fe eq total
    have proj := spin_project sym loop ff fe reach first (fun x => (total x).imp (fun _ r => r.1))
    have fv := spin_other_axis sym loop run eq fe reach proj (spin_response sym loop run ff fe yv.1 miss)
    exact spin_axis_edge sym loop jj p h a fj fv (xu.2 j ej) (yv.2 j ej)
  exact spin_edge sym ff loop fe xu.1 yv.1 hit

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinMotion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Reconstruct the entire perpendicular motion directly from a
    pointwise existence test. It carries f to e, including those
    literal names. No relation to act as a motion is an input. -/
theorem spin_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (total : ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x) :
    hs_perp_motion Q (fun x u => TurnAt Q f e x u ∧ ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x) ∧
    (TurnAt Q f e f e ∧ ∀ j, TurnAt Q f e e j → Contact.Match Q e j e f) := by
  obtain ⟨v,fv,all⟩ := total f
  have row := spin_unit sym loop ff fe eq fv
  refine ⟨⟨⟨total,spin_onto sym loop run ff fe eq total,?_⟩,?_⟩,
    spin_rename fv row,fun k ek => spin_change row (all k ek)⟩
  · intro x y u w xu yw
    exact spin_compare sym loop run ff fe eq total xu yw
  intro x u xu y yx yu
  exact (spin_quiet sym).mp xu.1.1 y (frame_direction.mpr (total_aligned_flip yx)) (sym _ _ yu)


/-- First recover the motion. The unit-column condition is used
    only afterwards in the argument for the cycle and geometry. -/
theorem spin_recover (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x) : DirectionTests Q e := by
  obtain ⟨sym,loop,col,roots,f,ff,fe,eq,total⟩ := h
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  obtain ⟨rot,across⟩ := spin_motion sym loop run ff fe eq total
  exact lift_column ⟨sym,loop,roots,_,f,rot,across,eq⟩ fun k ke miss => by
    obtain ⟨t,kt,hit⟩ := col k ke
    exact miss t kt hit

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinDiagonal
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Along any direction contacting e, every live test is attained
    by a paired change. The two projections suffice for this. -/
theorem spin_line (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (proj : ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b)
    (ce : Q c e) (ct : Contact.A Q c t) (live : ¬ Origin Q t) :
    ∃ U V, sc_pair Q U V ∧ U c t := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (lift_at_mark eq) t with quiet|⟨k,ek,tk⟩
  · have ft := spin_other_axis sym loop run eq fe reach proj quiet
    obtain ⟨_,_,p,h⟩ := (reach t ft).resolve_left live
    have fc := frame_direction.mpr (total_aligned_flip ((p.1.2.2 h c).mpr (frame_direction.mp ct)))
    exact ((spin_quiet sym).mp fe c fc (sym _ _ ce)).elim
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp ek)).resolve_left
    (fun z => z t (sym _ _ tk))
  obtain ⟨y,yt⟩ := p.2.1.2.1 t
  have ye := (p.2.2 h yt).mpr (sym _ _ tk)
  have cy := ge_touch ((p.2.1.2.2 yt c).mpr (frame_direction.mp ct)) ce (sym _ _ ye)
  obtain ⟨z,cz⟩ := p.2.1.1 c
  have q := sc_swap sym p
  obtain ⟨_,r,sat⟩ := ge_saturate q
  exact ⟨_,_,r,sat _ _ _ cz (rw_pair_congr q cz yt cy)⟩


/-- Any input on the f-axis acquires the e-reading of the unit.
    The step preserves its f-reading. -/
theorem spin_step_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (fb : Contact.A Q f b) (bc : LocalStep Q e f b c) : Q c e ∧ Contact.Agree Q f b c := by
  obtain ⟨o,zero,oe⟩ := spin_blank sym loop run eq fe
  have quiet := (spin_quiet sym).mp (spin_other_quiet sym loop run fe reach fb)
  have bo : Contact.Agree Q e b o := fun t et =>
    ⟨fun q => (quiet t et q).elim,fun q => (zero t q).elim⟩
  have ce := ((lift_equality.mp eq).2 e b o c e bc oe).mp bo
  exact ⟨(ce e (.inl (fun _ => Iff.rfl))).mpr loop,(frame_directional sym).mpr
    ((lift_step sym eq).2.2 bc)⟩


/-- A contact with e is the unit step from its projection onto f. -/
theorem spin_step_back (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (ce : Q c e) (fb : Contact.A Q f b) (cb : Contact.Agree Q f c b) :
    ∃ v, LocalStep Q e f b v ∧ Contact.Row Q v c := by
  obtain ⟨v,bv⟩ := (lift_equality.mp eq).1 b
  obtain ⟨ve,keep⟩ := spin_step_axis sym loop run fe eq reach fb bv
  exact ⟨v,bv,lift_two_axes eq v c ((frame_directional sym).mpr (rb_shift_meet sym ve ce))
    (fun t ft => (keep t ft).symm.trans (cb t ft).symm)⟩


/-- Transport a diagonal comparison across a corner. Both points
    contact e, so every test on the e-axis reads them alike. -/
theorem spin_diagonal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (proj : ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b)
    (de : Q d e) (ce : Q c e) (m : Contact.Match Q c c d d)
    (ea : Contact.A Q e a) (da : Contact.Agree Q d d a) : Contact.Agree Q c c a := by
  have same := (frame_directional sym).mpr (rb_shift_meet sym de ce)
  intro t ct
  have test (live : ¬ Origin Q t) : Q c t ↔ Q a t := by
    obtain ⟨_,_,p,h⟩ := spin_line sym loop run fe eq reach proj ce ct live
    obtain ⟨i,di⟩ := p.1.1 d
    obtain ⟨v,va⟩ := p.2.1.2.1 a
    have av := frame_direction.mpr ((p.2.1.2.2 va e).mpr (frame_direction.mp ea))
    have left := m _ _ (repeat_paired.mpr p) t i h di
    have right := (p.2.2 di va).symm.trans ((same v av).trans (p.2.2 h va))
    have middle := da i (frame_direction.mpr (p.1.aligned di))
    have ai : Q i d ↔ Q i a :=
      ⟨fun q => sym _ _ (middle.mp (sym _ _ q)),fun q => sym _ _ (middle.mpr (sym _ _ q))⟩
    have r := left.trans (ai.trans right)
    exact ⟨fun q => sym _ _ (r.mp (sym _ _ q)),fun q => sym _ _ (r.mpr (sym _ _ q))⟩
  exact ⟨fun q => (test (fun z => z c (sym _ _ q))).mp q,
    fun q => (test (fun z => z a (sym _ _ q))).mpr q⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinCorner
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The two diagonals are observed after the same unit step.
    Pulling (5) back forces the projection of c to contact itself. -/
theorem spin_pull (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (proj : ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b)
    (fd : LocalStep Q e f f d) (ce : Q c e) (m : Contact.Match Q c c d d)
    (fb : Contact.A Q f b) (cb : Contact.Agree Q f c b) : Q b c := by
  have eval := lift_equality.mp eq
  obtain ⟨de,keep⟩ := spin_step_axis sym loop run fe eq reach (.inl (fun _ => Iff.rfl)) fd
  have df := (keep f (.inl (fun _ => Iff.rfl))).mp ff
  obtain ⟨a,ea⟩ := eval.1 e
  have fa : sx_quiet Q f a := by
    intro t ft at'
    exact fe t ft (((lift_step sym eq).2.2 ea t ft).mpr at')
  have axis := (spin_axis sym loop run eq fe).mp fa
  have read : Contact.Agree Q d f e :=
    (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ df) (sym _ _ de))
  have da := (eval.2 d f e d a fd ea).mp read
  have ca := spin_diagonal sym loop run fe eq reach proj de ce m axis da
  obtain ⟨v,bv,vc⟩ := spin_step_back sym loop run fe eq reach ce fb cb
  have be := (eval.2 c b e v a bv ea).mpr (fun t ct => (vc t).trans (ca t ct))
  exact (be c (.inl (fun _ => Iff.rfl))).mpr (sym _ _ ce)


/-- At a corner d obtained by taking one step from f, its answer c
    agrees on f with every answer j at e. In particular j contacts
    itself. This does not require an extra comparison at e. -/
theorem spin_corner (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (proj : ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b) (ej : TurnAt Q f e e j) :
    Q j j ∧ ∃ d c, Q d e ∧ Q d f ∧ Q c e ∧ sx_quiet Q d c ∧ Contact.Agree Q f c j := by
  obtain ⟨d,fd⟩ := (lift_equality.mp eq).1 f
  obtain ⟨de,keep⟩ := spin_step_axis sym loop run fe eq reach (.inl (fun _ => Iff.rfl)) fd
  have df := (keep f (.inl (fun _ => Iff.rfl))).mp ff
  obtain ⟨c,dc⟩ := one d
  have ce := (spin_mark sym ff loop fe dc).mp df
  have m := dc.2.2 d c df ce dc.1
  obtain ⟨b,fb,cb⟩ := proj c
  have bc := spin_pull sym loop run ff fe eq reach proj fd ce m fb cb
  have jc := (ej.2.2 d c df ce dc.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) j d rfl rfl).mpr de
  have fj := spin_other_axis sym loop run eq fe reach proj ej.1
  obtain ⟨_,_,p,h⟩ := (reach j fj).resolve_left (fun z => z c jc)
  have bj := ge_touch ((p.1.2.2 h b).mp (total_aligned_flip (frame_direction.mp fb))) bc jc
  have cj : Contact.Agree Q f c j := fun t ft => (cb t ft).trans (bj t)
  exact ⟨(cj j fj).mp (sym _ _ jc),d,c,de,df,ce,dc.1,cj⟩


/-- On the e-axis the second comparison follows by replacing the
    two corners with their projections onto the relevant axes. -/
theorem spin_axis_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (proj : ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b) (ej : TurnAt Q f e e j)
    (xu : TurnAt Q f e x u) (ex : Contact.A Q e x) : Contact.Match Q u j e x := by
  obtain ⟨_,d,c,de,df,ce,miss,cj⟩ := spin_corner sym loop run ff fe eq one reach proj ej
  have quiet := spin_response sym loop run ff fe xu ((spin_axis sym loop run eq fe).mpr ex)
  have fu := spin_other_axis sym loop run eq fe reach proj quiet
  have same := (frame_directional sym).mpr (rb_shift_meet sym de loop)
  intro H G r i k ui ek
  obtain ⟨l,dl⟩ := r.1.1 d
  obtain ⟨t,tx⟩ := r.2.1.2.1 x
  have fi := (r.1.2.2 ui f).mp fu
  have et := (r.2.1.2.2 tx e).mpr ex
  have m := xu.2.2 d c df ce miss H G r i l ui dl
  have ji : Q i j ↔ Q i c :=
    ⟨fun q => sym _ _ ((cj i fi).mpr (sym _ _ q)),fun q => sym _ _ ((cj i fi).mp (sym _ _ q))⟩
  exact ji.trans (m.trans ((r.2.2 dl tx).symm.trans ((same t et).trans (r.2.2 ek tx))))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinJoint
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Extend the comparison on the first axis to every input. At a
    contact off the axis, apply the normalized edge test in reverse.
    The image of the test point is fixed by its reading on f. -/
theorem spin_extend (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u)
    (xu : TurnAt Q f e x u) (ej : TurnAt Q f e e j) : Contact.Match Q u j e x := by
  obtain ⟨o,zero,_⟩ := spin_blank sym loop run eq fe
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have reach := spin_reach sym loop run ff fe eq one
  have first := spin_names sym loop off run zero ff loop
    (fun t et => contact_reach sym loop run (frame_direction.mp et))
    (lift_at_mark eq) (sc_refl Q) (t:=e) rfl
  have proj := spin_project sym loop ff fe reach first one
  rcases spin_visible sym loop run eq ff fe xu with miss|hit
  · exact spin_axis_match sym loop run ff fe eq one reach proj ej xu
      ((spin_axis sym loop run eq fe).mp miss)
  have jj := (spin_corner sym loop run ff fe eq one reach proj ej).1
  have fj := spin_other_axis sym loop run eq fe reach proj ej.1
  obtain ⟨_,_,a,h⟩ := (reach j fj).resolve_left (fun z => z j jj)
  intro H G r i y ui ey
  have p := repeat_paired.mp r
  have axis := frame_direction.mpr (p.1.aligned ey)
  obtain ⟨v,yv⟩ := one y
  have m := spin_axis_match sym loop run ff fe eq one reach proj ej yv axis
  have quiet := spin_response sym loop run ff fe yv ((spin_axis sym loop run eq fe).mpr axis)
  have fv := spin_other_axis sym loop run eq fe reach proj quiet
  obtain ⟨b,vb⟩ := p.2.1.1 v
  obtain ⟨c,ec⟩ := p.2.1.1 e
  have cy := sym _ _ ((p.2.2 ey ec).mp loop)
  have bj := (m _ _ (repeat_paired.mpr (sc_swap sym p)) b c vb ec).mpr cy
  have fb := (p.2.1.2.2 vb f).mp (frame_direction.mp fv)
  have same := ge_touch ((a.1.2.2 h b).mp (total_aligned_flip fb)) bj jj
  have flip : Q u v ↔ Q v u := ⟨sym _ _,sym _ _⟩
  exact (rw_column sym same).symm.trans ((p.2.2 ui vb).symm.trans
    (flip.trans (spin_edge sym ff loop fe yv xu hit).symm))


/-- Every answer passes the comparison at every image of e. -/
theorem spin_joint (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x := by
  intro x
  obtain ⟨u,xu⟩ := one x
  exact ⟨u,xu,fun _ ej => spin_extend sym loop run ff fe eq one xu ej⟩


/-- No global motion, its inverse or its period occurs as an input. -/
theorem spin_forward (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, ∃ u, TurnAt Q f e x u) : DirectionTests Q e := by
  obtain ⟨sym,loop,col,roots,f,ff,fe,eq,one⟩ := h
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  exact spin_recover ⟨sym,loop,col,roots,f,ff,fe,eq,spin_joint sym loop run ff fe eq one⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinConjugate
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A genuine motion matches every cell in reverse order. The
    inverse partner of each change is derived by conjugation. -/
theorem spin_conjugate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (slide : Slide Q f T) (oe : T o e)
    (xu : R x u) (pq : R p q) : Contact.Match Q u q p x := by
  intro A B h i j ui pj
  have pair := repeat_paired.mp h
  obtain ⟨b,bq⟩ := pair.2.1.2.1 q
  obtain ⟨c,jc⟩ := rot.1.left j
  have row := early_conj_motion sym loop zero rot fe slide oe run pair pj pq jc bq
  exact (pair.2.2 ui bq).symm.trans ((rw_column sym row).symm.trans
    ((rot.1.edge xu jc).symm.trans ⟨sym _ _,sym _ _⟩))


/-- At p contacting f, agreement in the directions of e and p
    suffices. Carry the readings to the transverse direction and
    to a direction contacting e. No placement theorem is needed. -/
theorem spin_separate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (pf : Q p f) :
    Generation.Separates Q e p := by
  intro x y a b
  obtain ⟨u,xu⟩ := rot.1.left x
  obtain ⟨v,yv⟩ := rot.1.left y
  obtain ⟨c,pc⟩ := rot.1.left p
  obtain ⟨j,ej⟩ := rot.1.left e
  have live : ¬ Origin Q j := fun z => (rot.1.origin ej).mpr z e loop
  have miss : Same Q e j o := fun t et =>
    ⟨fun h => (rot.2 e j ej t (total_aligned_flip (rw_align et)) (sym _ _ h)).elim,
      fun h => (zero t h).elim⟩
  obtain ⟨_,_,r',fj⟩ := local_transverse sym loop zero rot fe run cover live miss
  have same := rsl_read sym (rb_shift_back r') fj (hs_turn_same rot.1 ej xu yv a)
  exact (ir_push_row rot.1 xu yv).mpr
    (early_separate_f sym loop zero rot fe run cover slide oe ((rot.1.edge pc fe).mp pf)
      same (hs_turn_same rot.1 pc xu yv b))


/-- A normalized pair determines the actual image up to its row.
    The contact with e fixes the scale on the silent direction. -/
theorem spin_normal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (pf : Q p f)
    (qe : Q q e) (quiet : sx_quiet Q p q) (pc : R p c) : Contact.Row Q c q := by
  have first := rb_shift_meet sym ((rot.1.edge pc fe).mp pf) qe
  have other : Same Q p c q := fun t pt =>
    ⟨fun h => (rot.2 p c pc t (total_aligned_flip (rw_align pt)) (sym _ _ h)).elim,
      fun h => (quiet t pt h).elim⟩
  exact spin_separate sym loop zero rot fe run cover slide oe pf first other


/-- Every actual image passes the first test. -/
theorem spin_first (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (xu : R x u) :
    TurnAt Q f e x u := by
  refine ⟨fun t xt ut => rot.2 x u xu t (total_aligned_flip (rw_align xt)) (sym _ _ ut),
    fun miss => rr_quiet rot.1.flip fe xu miss,
    ?_⟩
  intro p q pf qe pq
  obtain ⟨c,pc⟩ := rot.1.left p
  have row := spin_normal sym loop zero rot fe run cover slide oe pf qe pq pc
  have m := spin_conjugate sym loop zero rot fe run slide oe xu pc
  exact fun A B h i j ui pj => (rw_column sym row).symm.trans (m A B h i j ui pj)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinIdentify
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- For a genuine motion, one common contact suffices to prove
    uniqueness of the first test, even away from the marks. -/
theorem spin_identify (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (de : Q d e) (df : Q d f)
    (xu : R x u) (xv : TurnAt Q f e x v) : Contact.Row Q u v := by
  obtain ⟨c,dc⟩ := rot.1.left d
  have ce := (rot.1.edge dc fe).mp df
  have miss : sx_quiet Q d c := fun t dt ct =>
    rot.2 d c dc t (total_aligned_flip (rw_align dt)) (sym _ _ ct)
  have first := spin_conjugate sym loop zero rot fe run slide oe xu fe
  have second := spin_conjugate sym loop zero rot fe run slide oe xu dc
  have quiet : sx_quiet Q f e := fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et)
  have em := raw_transpose sym (raw_chain first (raw_flip
    (spin_reference ((rot.1.edge fe fe).mpr loop) loop quiet xv)))
  have cm := raw_transpose sym (raw_chain second (raw_flip (xv.2.2 d c df ce miss)))
  have same : Same Q c u v := by
    intro t ct
    have test (live : ¬ Origin Q t) : Q u t ↔ Q v t := by
      obtain ⟨_,_,p,h⟩ := early_line_motion sym loop zero rot fe run cover ce (rw_align ct) live
      have m := cm _ _ (repeat_paired.mpr p) t t h h
      exact ⟨fun ut => sym _ _ (m.mp (sym _ _ ut)),fun vt => sym _ _ (m.mpr (sym _ _ vt))⟩
    exact ⟨fun ut => (test (fun z => z u (sym _ _ ut))).mp ut,
      fun vt => (test (fun z => z v (sym _ _ vt))).mpr vt⟩
  exact early_unit_perp sym loop zero rot fe run cover slide oe de dc
    ((frame_directional sym).mp (raw_agree sym loop run em)) same


/-- Characterize the action of any such motion by an intrinsic
    comparison. The expression on the right allows all names of a row. -/
theorem spin_graph (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (x u : X) :
    TurnAt Q f e x u ↔ ∃ v, R x v ∧ Contact.Row Q v u := by
  obtain ⟨o,zero,oe⟩ := lift_blank sym loop run rot fe eq
  obtain ⟨_,d,de,df,_⟩ := (lift_equality.mp eq).1 e
  have cover := lift_cover sym loop run rot fe eq
  have slide := local_slide sym loop zero rot fe (lift_whole sym loop run rot fe eq)
    cover (lift_step sym eq) oe
  constructor
  · intro test
    obtain ⟨v,xv⟩ := rot.1.left x
    exact ⟨v,xv,spin_identify sym loop zero rot fe run cover slide ⟨e,oe,am_refl⟩ de df xv test⟩
  rintro ⟨v,xv,row⟩
  exact spin_rename (spin_first sym loop zero rot fe run cover slide ⟨e,oe,am_refl⟩ xv) row

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinCanonical
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Each original motion supplies the pointwise test, for the same marks. -/
theorem spin_trials (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ∀ x, ∃ u, TurnAt Q f e x u := by
  intro x
  obtain ⟨u,xu⟩ := rot.1.left x
  exact ⟨u,(spin_graph sym loop run rot fe eq x u).mpr ⟨u,xu,fun _ => Iff.rfl⟩⟩


/-- The first test itself gives the entire relation, including all
    representatives of each output row. -/
theorem spin_canonical (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    hs_perp_motion Q (TurnAt Q f e) ∧ TurnAt Q f e f e := by
  have total := spin_joint sym loop run ff fe eq one
  obtain ⟨rot,across⟩ := spin_motion sym loop run ff fe eq total
  refine ⟨⟨⟨one,?_,?_⟩,?_⟩,across.1⟩
  · intro u
    obtain ⟨x,xu⟩ := rot.1.right u
    exact ⟨x,xu.1⟩
  · intro x y u v xu yv
    exact rot.1.edge ⟨xu,fun _ ej => spin_extend sym loop run ff fe eq one xu ej⟩
      ⟨yv,fun _ ej => spin_extend sym loop run ff fe eq one yv ej⟩
  intro x u xu y yx yu
  exact (spin_quiet sym).mp xu.1 y (frame_direction.mpr (total_aligned_flip yx)) (sym _ _ yu)


/-- Every chain of four answers returns the entire row. -/
theorem spin_period (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u)
    (xy : TurnAt Q f e x y) (yz : TurnAt Q f e y z)
    (zu : TurnAt Q f e z u) (uv : TurnAt Q f e u v) : Contact.Row Q x v := by
  obtain ⟨rot,h⟩ := spin_canonical sym loop run ff fe eq one
  obtain ⟨o,zero,oe⟩ := lift_blank sym loop run rot h eq
  have cover := lift_cover sym loop run rot h eq
  have slide := local_slide sym loop zero rot h (lift_whole sym loop run rot h eq)
    cover (lift_step sym eq) oe
  exact early_four_turns sym loop zero rot h slide ⟨e,oe,am_refl⟩ run cover
    (lift_two_axes eq) xy yz zu uv


/-- Reversing one step is exactly taking three forward steps.
    The endpoints have their original names. -/
theorem spin_inverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    TurnAt Q f e x y ↔
    ∃ z u, TurnAt Q f e y z ∧ TurnAt Q f e z u ∧ TurnAt Q f e u x := by
  constructor
  · intro xy
    obtain ⟨z,yz⟩ := one y
    obtain ⟨u,zu⟩ := one z
    obtain ⟨v,uv⟩ := one u
    have row := spin_period sym loop run ff fe eq one xy yz zu uv
    exact ⟨z,u,yz,zu,spin_rename uv (fun t => (row t).symm)⟩
  rintro ⟨z,u,yz,zu,ux⟩
  obtain ⟨v,xv⟩ := one x
  have row := spin_period sym loop run ff fe eq one yz zu ux xv
  exact spin_rename xv (fun t => (row t).symm)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinCriterion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Convert the earlier conditions to comparisons, even for a table
    that fails to make contact along some of its own directions. -/
theorem spin_required (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, ∃ u, TurnAt Q f e x u := by
  obtain ⟨sym,loop,roots,_,f,rot,fe,eq⟩ := h
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  exact ⟨sym,loop,roots,f,(rot.1.edge fe fe).mpr loop,
    fun t ft et => rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et),
    eq,spin_trials sym loop run rot fe eq⟩


/-- At a self-contacting mark these tests are necessary and sufficient
    for a kernel pair. No motion or chosen inverse is supplied. -/
theorem spin_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, ∃ u, TurnAt Q f e x u := by
  refine ⟨?_,fun h => contact_direction_iff.mp (spin_forward h)⟩
  intro sol
  obtain ⟨sym,loop,col,rest⟩ := lift_criterion.mp sol
  exact ⟨sym,loop,col,(spin_required ⟨sym,loop,rest⟩).2.2⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSpinPoint
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- At x=k, (4) and (5) are reflexive, so the common-output test
    alone supplies an answer at every point. -/
theorem spin_reflexive (h : ∀ k x, Contact.A Q k x → Contact.Agree Q k x k →
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) :
    ∀ x, ∃ u, TurnAt Q f e x u := by
  intro x
  obtain ⟨u,xu,_⟩ := h x x (.inl (fun _ => Iff.rfl)) (fun _ _ => Iff.rfl)
  exact ⟨u,xu⟩


/-- The input rows agree exactly when they have a common output.
    Totality supplies both names. Exact comparison and renaming put
    them on the same output name. -/
theorem spin_same (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) (x k : X) :
    Contact.Row Q x k ↔ ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u := by
  have rot := (spin_canonical sym loop run ff fe eq one).1
  constructor
  · intro row
    obtain ⟨u,xu⟩ := one x
    obtain ⟨v,kv⟩ := one k
    have uv := (ir_push_row rot.1 xu kv).mp row
    exact ⟨v,spin_rename xu uv,kv⟩
  rintro ⟨u,xu,ku⟩
  exact (ir_push_row rot.1 xu ku).mpr (fun _ => Iff.rfl)


/-- The converse follows before any recovery of the full solution. -/
theorem spin_exact (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (h : ∀ k x, Contact.A Q k x → Contact.Agree Q k x k →
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) :
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u := by
  intro k x
  refine ⟨fun p => h k x p.1 p.2,fun same => ?_⟩
  have row := (spin_same sym loop run ff fe eq (spin_reflexive h) x k).mpr same
  exact ⟨.inl row,fun t _ => row t⟩


/-- The proposed test already rules out a live point that is silent
    on its own direction. It would share the output of the blank. -/
theorem spin_detect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (h : ∀ k x, Contact.A Q k x → Contact.Agree Q k x k →
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) :
    ∀ k, Q k e → ¬ (∀ t, Contact.A Q k t → ¬ Q k t) := by
  intro k ke miss
  obtain ⟨o,zero,_⟩ := spin_blank sym loop run eq fe
  have same := h k o (.inr (fun ⟨t,_,ot⟩ => zero t ot))
    (fun t kt => ⟨fun q => (zero t q).elim,fun q => (miss t kt q).elim⟩)
  have row := (spin_same sym loop run ff fe eq (spin_reflexive h) o k).mpr same
  exact zero e ((row e).mpr ke)


/-- The one-way test supplies both the motion and the column argument. -/
theorem spin_suffices (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, Contact.A Q k x → Contact.Agree Q k x k →
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) :
    DirectionTests Q e := by
  obtain ⟨sym,loop,roots,f,ff,fe,eq,share⟩ := h
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  obtain ⟨rot,across⟩ := spin_canonical sym loop run ff fe eq (spin_reflexive share)
  exact lift_column ⟨sym,loop,roots,_,f,rot,across,eq⟩ (spin_detect sym loop run ff fe eq share)


/-- The solved table supplies the equality at the same marks. -/
theorem spin_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u := by
  obtain ⟨sym,loop,_,roots,f,ff,fe,eq,one⟩ := spin_criterion.mp s
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  have point := self_point (contact_direction_iff.mpr s)
  exact ⟨sym,loop,roots,f,ff,fe,eq,fun k x =>
    (point k x).symm.trans (spin_same sym loop run ff fe eq one x k)⟩


/-- At fixed marks the implication already supplies the equality. -/
theorem spin_reduce :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, Contact.A Q k x → Contact.Agree Q k x k →
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u := by
  constructor
  · rintro ⟨sym,loop,roots,f,ff,fe,eq,share⟩
    have off : ¬ ∀ t, Contact.A Q e t := fun all =>
      (spin_quiet sym).mp fe e (local_incidence (all f)) loop
    have run := (lift_square sym loop off).mpr roots
    exact ⟨sym,loop,roots,f,ff,fe,eq,spin_exact sym loop run ff fe eq share⟩
  rintro ⟨sym,loop,roots,f,ff,fe,eq,share⟩
  exact ⟨sym,loop,roots,f,ff,fe,eq,fun k x a b => (share k x).mp ⟨a,b⟩⟩


/-- Joint return of (4) and (5). The unit column, a global motion,
    its period and any scalar or kernel table are absent on the right. -/
theorem spin_recognition :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u :=
  ⟨spin_necessary,fun h => contact_direction_iff.mp (spin_suffices (spin_reduce.mpr h))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBlankTest
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Compare a perpendicular answer with every perpendicular pair
    at the two unit contacts. There is no clause for reflection of
    a silent reading. -/
def TestAt (Q : X → X → Prop) (f e x u : X) :=
  sx_quiet Q x u ∧
    ∀ p q, Q p f → Q q e → sx_quiet Q p q → Contact.Match Q u q p x


theorem blank_forget (xu : TurnAt Q f e x u) : TestAt Q f e x u :=
  ⟨xu.1,xu.2.2⟩


theorem blank_total (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∀ x, ∃ u, TestAt Q f e x u := by
  intro x
  obtain ⟨u,xu,_⟩ := (share x x (.inl rfl)).mp (fun _ _ => Iff.rfl)
  exact ⟨u,xu⟩


/-- At the blank, (5) is comparison of the whole row. -/
theorem blank_read (zero : Origin Q o) :
    Contact.Agree Q o x o ↔ Origin Q x := by
  refine ⟨fun same t xt => zero t ((same t (.inr ?_)).mp xt),?_⟩
  · exact fun ⟨a,oa,_⟩ => zero a oa
  exact fun z t _ => ⟨fun q => (z t q).elim,fun q => (zero t q).elim⟩


theorem blank_self (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) :
    TestAt Q f e o o := by
  refine ⟨fun t _ => zero t,?_⟩
  intro p q _ _ _ H G h b i ob _
  have z := (sc_origin (repeat_paired.mp h) ob).mp zero
  exact ⟨fun hit => (z q hit).elim,fun hit => (zero i (sym _ _ hit)).elim⟩


/-- Only the converse of sharing at the blank is needed here. -/
theorem blank_reflect (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (back : ∀ x, (∃ u, TestAt Q f e x u ∧ TestAt Q f e o u) → Contact.Agree Q o x o) :
    ∀ t, TestAt Q f e t o → Origin Q t :=
  fun x xo => (blank_read zero).mp (back x ⟨o,xo,blank_self sym zero⟩)


/-- If x is silent at every paired image of f, then each test t
    in the f direction that contacts x would admit the blank.
    At a hypothetical contact the paired image of f must equal t
    as a row, making that image visible at x. -/
theorem blank_hidden (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (miss : ∀ H G a, Contact.Paired Q H G → H f a → ¬ Q a x)
    (ft : Contact.A Q f t) (xt : Q x t) : TestAt Q f e t o := by
  refine ⟨fun z _ => zero z,?_⟩
  intro p q pf _ _ H G r b i ob pi
  have z := (sc_origin (repeat_paired.mp r) ob).mp zero
  refine ⟨fun hit => (z q hit).elim,?_⟩
  intro it
  apply False.elim
  obtain ⟨g,fg⟩ := r.2.1.1 f
  have ig := (r.2.2 pi fg).mp pf
  have tg := (r.2.1.2.2 fg t).mp (local_incidence ft)
  have row := ge_touch (frame_direction.mp tg) (sym _ _ it) (sym _ _ ig)
  exact miss G H g (repeat_paired.mpr (sc_swap sym (repeat_paired.mp r))) fg
    ((row x).mp (sym _ _ xt))


/-- Silence on e excludes a contact after every change of f. -/
theorem blank_unseen (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e)
    (xu : TestAt Q f e x u) (quiet : sx_quiet Q e u) :
    ∀ H G a, Contact.Paired Q H G → H f a → ¬ Q a x := by
  intro H G a r fa ax
  obtain ⟨v,uv⟩ := r.1.1 u
  obtain ⟨b,be⟩ := r.2.1.2.1 e
  have ve := (xu.2 f e ff loop fe H G r v a uv fa).mpr ax
  exact (spin_quiet sym).mp quiet b ((r.2.1.2.2 be e).mpr (.inl (fun _ => Iff.rfl)))
    ((r.2.2 uv be).mpr ve)


/-- Reflection of a silent reading follows from the test at the
    blank. No whole-table geometry, steps or motion is needed. -/
theorem blank_silent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e) (zero : Origin Q o)
    (back : ∀ t, TestAt Q f e t o → Origin Q t)
    (xu : TestAt Q f e x u) (quiet : sx_quiet Q e u) : sx_quiet Q f x := by
  have miss := blank_unseen sym loop ff fe xu quiet
  intro t ft xt
  exact back t (blank_hidden sym zero miss (frame_direction.mpr (rw_align ft)) xt)
    x (sym _ _ xt)


/-- At fixed marks the two predicates coincide on every pair. -/
theorem blank_test (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e) (zero : Origin Q o)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) (x u : X) :
    TestAt Q f e x u ↔ TurnAt Q f e x u := by
  have back := blank_reflect sym zero (fun t h => (share o t (.inr zero)).mpr h)
  exact ⟨fun xu => ⟨xu.1,blank_silent sym loop ff fe zero back xu,xu.2⟩,blank_forget⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBlankAccess
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A point sharing a blank output with a blank has no contacts. -/
theorem blank_output (sym : ∀ x y, Q x y → Q y x) (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u))
    (xu : TestAt Q f e x u) (z : Origin Q u) : Origin Q x :=
  blank_reflect sym z (fun t h => (share u t (.inr z)).mpr h) x xu


/-- The answer at e cannot be blank. Its silence in the direction of
    e supplies a point outside that direction and a blank projection. -/
theorem blank_start (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    Contact.Reproduce Q e ∧ ∃ o, Origin Q o := by
  obtain ⟨j,ej⟩ := blank_total share e
  have quiet := (spin_quiet sym).mp ej.1
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => blank_output sym share ej (fun t => quiet t (all t)) e loop
  have run := (lift_square sym loop off).mpr roots
  obtain ⟨o,eo,jo⟩ := lift_at_mark eq j
  refine ⟨run,o,?_⟩
  rcases contact_reach sym loop run (frame_direction.mp eo) with z|⟨_,_,p,h⟩
  · exact z
  obtain ⟨v,ev⟩ := p.2.1.1 e
  have a := frame_direction.mpr (p.2.1.aligned ev)
  exact (quiet v a ((jo v a).mpr ((p.2.2 h ev).mp loop))).elim


/-- A live point of the second direction cannot be excluded
    from all paired changes of its mark. This is double negation. -/
theorem blank_access (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (back : ∀ t, TestAt Q f e t o → Origin Q t) : ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t := by
  intro t ft live miss
  apply live
  apply back
  refine ⟨fun b _ => zero b,?_⟩
  intro p q pf _ _ H G h a i oa pi
  have pair := repeat_paired.mp h
  have z := (sc_origin pair oa).mp zero
  refine ⟨fun aq => (z q aq).elim,?_⟩
  intro it
  obtain ⟨b,bt⟩ := pair.2.1.2.1 t
  have bf := (pair.2.1.2.2 bt f).mpr (frame_direction.mp ft)
  have bp := sym _ _ ((pair.2.2 pi bt).mpr it)
  have fb := ge_touch bf (sym _ _ pf) bp
  obtain ⟨g,fg⟩ := pair.2.1.1 f
  obtain ⟨_,s,sat⟩ := ge_saturate (sc_swap sym pair)
  exact (miss ⟨_,_,s,sat _ _ _ fg (rw_pair_congr (sc_swap sym pair) fg bt fb)⟩).elim


/-- Equal readings on two marks determine a row. In particular
    a point silent in both is blank. -/
theorem blank_both (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x := by
  have row := both x o
    (fun t et => ⟨fun h => ((spin_quiet sym).mp ex t et h).elim,fun h => (zero t h).elim⟩)
    (fun t ft => ⟨fun h => ((spin_quiet sym).mp fx t ft h).elim,fun h => (zero t h).elim⟩)
  exact fun t h => zero t ((row t).mp h)


/-- The two marks do not contact each other. Otherwise both are
    corners and their common row makes the answer at e blank. -/
theorem blank_apart (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (zero : Origin Q o) (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) : ¬ Q f e := by
  intro h
  have row := local_corner sym both h ff loop (sym _ _ h)
  obtain ⟨j,ej⟩ := blank_total share e
  have fj : sx_quiet Q f j := by
    intro t ft
    have et := frame_direction.mpr (total_aligned_flip
      (am_along (total_aligned_flip (rw_align ft)) row))
    exact (spin_quiet sym).mp ej.1 t et
  exact blank_output sym share ej (blank_both sym zero both ej.1 fj) e loop


/-- Any two normalized inputs with a common perpendicular output
    have the same row, by testing at every x. -/
theorem blank_unique (one : ∀ x, ∃ u, TestAt Q f e x u)
    (pf : Q p f) (df : Q d f) (we : Q r e)
    (pw : sx_quiet Q p r) (dw : sx_quiet Q d r) : Contact.Row Q p d := by
  intro x
  obtain ⟨u,xu⟩ := one x
  have id := repeat_paired.mpr (sc_refl Q)
  exact (xu.2 p r pf we pw Eq Eq id u p rfl rfl).symm.trans
    (xu.2 d r df we dw Eq Eq id u d rfl rfl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBlankStep
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A blank reading at a contact d of the mark f detects every
    possible b on f. Only double negation of access is required. -/
theorem blank_axis_zero (sym : ∀ x y, Q x y → Q y x)
    (reach : ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t)
    (df : Q d f) (fb : Contact.A Q f b) (miss : sx_quiet Q d b) : Origin Q b := by
  intro t bt
  apply reach b fb (fun z => z t bt)
  rintro ⟨_,_,p,h⟩
  obtain ⟨v,dv⟩ := p.2.1.1 d
  exact (spin_quiet sym).mp miss v (frame_direction.mpr (p.2.1.aligned dv))
    ((p.2.2 h dv).mp (sym _ _ df))


/-- On the blank input the middle point of the unit diagram is
    silent on f and contacts e. The output cannot be blank, since
    then f and the corner would admit this same middle point. -/
theorem blank_step (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (ff : Q f f)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∃ w r, Q w e ∧ sx_quiet Q f w ∧ LocalStep Q e f o r ∧
      sx_quiet Q f r ∧ ¬ Origin Q r := by
  obtain ⟨r,h⟩ := (lift_equality.mp eq).1 o
  have step := h
  obtain ⟨d,de,df,or',a,b,w,u,ea,oa,fb,ab,we,bw,eu,uw,ru⟩ := h
  have projected {a b : X} (z : Origin Q b) (ea : Contact.A Q e a)
      (oa : Contact.Agree Q e b a) : Origin Q a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,x⟩
    · exact z
    obtain ⟨t,et⟩ := p.2.1.1 e
    exact (z t ((oa t (frame_direction.mpr (p.2.1.aligned et))).mpr
      ((p.2.2 x et).mp loop))).elim
  have za := projected zero ea oa
  have reach := blank_access sym zero (fun t h => blank_output sym share h zero)
  have zb := blank_axis_zero sym reach df fb ((spin_quiet sym).mpr
    (fun t dt bt => za t ((ab t dt).mpr bt)))
  have fw : sx_quiet Q f w := (spin_quiet sym).mpr
    (fun t ft wt => zb t ((bw t ft).mpr wt))
  refine ⟨w,r,we,fw,step,(spin_quiet sym).mpr (fun t ft rt => zero t ((or' t ft).mpr rt)),?_⟩
  intro z
  have zu := projected z eu ru
  have dw : sx_quiet Q d w := (spin_quiet sym).mpr fun t dt wt => zu t ((uw t dt).mpr wt)
  have fd := blank_unique (blank_total share) ff df we fw dw
  exact blank_apart sym loop ff zero (lift_two_axes eq) share ((fd e).mpr de)


/-- Scale any live point silent at f to the unique such row
    contacting e. This is independent of perpendicularity of e,f. -/
theorem blank_scale (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (we : Q w e) (fw : sx_quiet Q f w) (fx : sx_quiet Q f x) (live : ¬ Origin Q x) :
    ∃ H G, sc_pair Q H G ∧ H x w := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (lift_at_mark eq) x with ex|⟨t,et,xt⟩
  · exact (live (blank_both sym zero (lift_two_axes eq) ex fx)).elim
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z x (sym _ _ xt))
  obtain ⟨b,bx⟩ := p.2.1.2.1 x
  have be := sym _ _ ((p.2.2 h bx).mpr (sym _ _ xt))
  have q := rb_shift_back (sc_swap sym p)
  have fb := (spin_quiet sym).mp (oc_quiet sym q bx fx)
  have bw := lift_two_axes eq b w ((frame_directional sym).mpr (rb_shift_meet sym be we))
    (fun i fi => ⟨fun a => (fb i fi a).elim,fun a => ((spin_quiet sym).mp fw i fi a).elim⟩)
  obtain ⟨_,r',sat⟩ := ge_saturate q
  exact ⟨_,_,r',sat _ _ _ bx bw⟩


/-- Carry the blank to the middle point. Reflection of (5) survives
    the paired change that transports the original local step. -/
theorem blank_travel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (we : Q w e) (fw : sx_quiet Q f w) (step : LocalStep Q e f o r)
    (fr : sx_quiet Q f r) (live : ¬ Origin Q r) :
    ∃ N, ContactForward Q f N ∧ N o w ∧
      ∀ k x y u v, N x u → N y v → Contact.Agree Q k u v → Contact.Agree Q k x y := by
  obtain ⟨_,_,p,rw⟩ := blank_scale sym loop run zero eq we fw fr live
  obtain ⟨_,q,h,oo⟩ := lift_keep_blank zero p rw
  refine ⟨_,(contact_conjugate sym (lift_step sym eq) q).1,⟨o,r,oo,step,h⟩,?_⟩
  rintro k x y u v ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩ same
  have bd := hs_pair_same sym q bu dv ((frame_directional sym).mp same)
  have ac := ((lift_equality.mp eq).2 k a c b d ab cd).mpr ((frame_directional sym).mpr bd)
  exact (frame_directional sym).mpr (hs_pair_same sym (rb_shift_back q) ax cy
    ((frame_directional sym).mp ac))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBlankCross
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A contact with the f direction at e would place a live point
    silent at e in contact with v, the answer at f. -/
theorem blank_across (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (ff : Q f f)
    (we : Q w e) (fw : sx_quiet Q f w) (ej : TestAt Q f e e j) (fv : TestAt Q f e f v)
    (p : sc_pair Q H G) (ft : H f t) (et : Q e t) :
    ∃ b, sx_quiet Q e b ∧ Q b v := by
  have vw := (fv.2 f w ff we fw Eq Eq (repeat_paired.mpr (sc_refl Q)) v f rfl rfl).mpr ff
  obtain ⟨_,_,a,vw'⟩ := blank_scale sym loop run zero eq we fw fv.1 (fun z => z w vw)
  obtain ⟨i,ji⟩ := p.1.1 j
  have iw := (ej.2 f w ff we fw _ _ (repeat_paired.mpr p) i t ji ft).mpr (sym _ _ et)
  obtain ⟨b,bi⟩ := a.2.1.2.1 i
  have eb := oc_quiet sym (rb_shift_back (sc_swap sym a)) bi (oc_quiet sym p ji ej.1)
  exact ⟨b,eb,sym _ _ ((a.2.2 vw' bi).mpr (sym _ _ iw))⟩


/-- If z is silent along e and matches q on f, a change carrying
    the blank to w must carry z to the row of q. Any common
    contact v of q and w is then silent against z. -/
theorem blank_cross (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f N) (ow : N o w)
    (back : ∀ k x y u v, N x u → N y v → Contact.Agree Q k u v → Contact.Agree Q k x y)
    (we : Q w e) (qe : Q q e) (wv : Q w v) (qv : Q q v)
    (ez : sx_quiet Q e z) (same : Same Q f z q) : sx_quiet Q v z := by
  obtain ⟨y,zy⟩ := m.1 z
  have zo : Same Q e z o := fun t et =>
    ⟨fun h => (ez t et h).elim,fun h => (zero t h).elim⟩
  have yw := m.2.1 (fun h => h e loop) zy ow zo
  have wq := rb_shift_meet sym we qe
  have yq := both y q
    ((frame_directional sym).mpr (fun t et => (yw t et).trans (wq t et)))
    ((frame_directional sym).mpr (fun t ft => (m.2.2 zy t ft).symm.trans (same t ft)))
  have yv := (yq v).mpr qv
  have test := back v z o y w zy ow ((frame_directional sym).mpr (rb_shift_meet sym yv wv))
  exact (spin_quiet sym).mpr fun t vt zt => zero t ((test t vt).mp zt)


/-- A single contact of q on f would give a paired image of b
    with the same reading there. The previous test forbids this.
    The double negations are eliminated only into False. -/
theorem blank_exclude (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f N) (ow : N o w)
    (back : ∀ k x y u v, N x u → N y v → Contact.Agree Q k u v → Contact.Agree Q k x y)
    (reach : ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t)
    (we : Q w e) (qe : Q q e) (wv : Q w v) (qv : Q q v)
    (eb : sx_quiet Q e b) (bv : Q b v) : sx_quiet Q f q := by
  intro a fa qa
  apply reach a (frame_direction.mpr (rw_align fa)) (fun z => z q (sym _ _ qa))
  rintro ⟨_,_,p,h⟩
  have fb : sx_quiet Q f b := by
    intro i fi bi
    apply reach i (frame_direction.mpr (rw_align fi)) (fun z => z b (sym _ _ bi))
    rintro ⟨_,_,r',k⟩
    have pair := sc_join (rb_shift_back r') p
    obtain ⟨z,bz⟩ := pair.2.1.1 b
    have za := sym _ _ ((pair.2.2 ⟨f,k,h⟩ bz).mp (sym _ _ bi))
    have fz := rsl_read sym (rb_shift_back p) h (rb_shift_meet sym za qa)
    have ez := oc_quiet sym (sc_swap sym pair) bz eb
    have vz := blank_cross sym loop zero both m ow back we qe wv qv ez fz
    have vb := oc_quiet sym (rb_shift_back (sc_swap sym pair)) bz vz
    exact (spin_quiet sym).mp vb v (.inl (fun _ => Iff.rfl)) bv
  exact blank_both sym zero both eb fb v bv

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBlankMarks
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- If every normalized pair starts in the row of f, every
    point silent at f has the blank as an answer. -/
theorem blank_collapse (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (all : ∀ p q, Q p f → Q q e → sx_quiet Q p q → Contact.Row Q f p)
    (fw : sx_quiet Q f w) : TestAt Q f e w o := by
  refine ⟨fun t _ => zero t,?_⟩
  intro p q pf qe quiet H G h a i oa pi
  have z := (sc_origin (repeat_paired.mp h) oa).mp zero
  have fp := all p q pf qe quiet
  have fi := (h.1.2.2 pi f).mp (.inl (fun t => (fp t).symm))
  exact ⟨fun h => (z q h).elim,fun h => ((spin_quiet sym).mp fw i fi (sym _ _ h)).elim⟩


/-- Perpendicularity is forced. An f-direction contact at e
    collapses every normalized pair to the same two rows, making
    the live middle point of the unit diagram indistinguishable
    from a blank at the test. -/
theorem blank_marks (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (ff : Q f f)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) : sx_quiet Q f e := by
  obtain ⟨w,r,we,fw,step,fr,live⟩ := blank_step sym loop run zero eq ff share
  obtain ⟨_,m,ow,back⟩ := blank_travel sym loop run zero eq we fw step fr live
  have reach := blank_access sym zero (fun t h => blank_output sym share h zero)
  have one := blank_total share
  obtain ⟨v,fv⟩ := one f
  obtain ⟨j,ej⟩ := one e
  have vw := (fv.2 f w ff we fw Eq Eq (repeat_paired.mpr (sc_refl Q)) v f rfl rfl).mpr ff
  intro t ft et
  apply reach t (frame_direction.mpr (rw_align ft)) (fun z => z e (sym _ _ et))
  rintro ⟨_,_,a,h⟩
  obtain ⟨b,eb,bv⟩ := blank_across sym loop run zero eq ff we fw ej fv a h et
  have all : ∀ p q, Q p f → Q q e → sx_quiet Q p q → Contact.Row Q f p := by
    intro p q pf qe pq
    have vq := (fv.2 p q pf qe pq Eq Eq (repeat_paired.mpr (sc_refl Q)) v p rfl rfl).mpr pf
    have fq := blank_exclude sym loop zero (lift_two_axes eq) m ow back reach
      we qe (sym _ _ vw) (sym _ _ vq) eb bv
    have qw := lift_two_axes eq q w ((frame_directional sym).mpr (rb_shift_meet sym qe we))
      ((frame_directional sym).mpr fun i fi =>
        ⟨fun h => (fq i fi h).elim,fun h => (fw i fi h).elim⟩)
    have pw : sx_quiet Q p w := fun i pi wi => pq i pi ((qw i).mpr wi)
    exact blank_unique one ff pf we fw pw
  exact blank_output sym share (blank_collapse sym zero all fw) zero e we


/-- The perpendicularity of the marks and the silent-reading
    implication in the old turn criterion follow from the same
    equality. Both are derived before using a motion. -/
theorem blank_restore (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    sx_quiet Q f e ∧ ∀ x u, TestAt Q f e x u ↔ TurnAt Q f e x u := by
  obtain ⟨run,o,zero⟩ := blank_start sym loop roots eq share
  have fe := blank_marks sym loop run zero eq ff share
  exact ⟨fe,blank_test sym loop ff fe zero share⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBlankDirection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
variable {X : Type} {Q R : X → X → Prop} {o : X}

/-- Point recovery by (4) and (5) is equivalent to interchanging
    a point with the blank in (5). This holds for any binary relation
    with a blank row, even without symmetry. -/
theorem blank_switch (zero : ∀ t, ¬ Q o t) :
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
    ∀ k, Contact.Agree Q k o k ↔ Contact.Agree Q o k o := by
  have ko (k : X) : Contact.A Q k o := .inr fun ⟨t,_,ot⟩ => zero t ot
  have ok (k : X) : Contact.A Q o k := .inr fun ⟨t,ot,_⟩ => zero t ot
  constructor
  · intro point k
    exact ⟨fun same t _ => ((point k o).mpr ⟨ko k,same⟩ t).symm,
      fun same t _ => (same t (ok t)).symm⟩
  intro swap k x
  refine ⟨fun row => ⟨.inl row,fun t _ => row t⟩,?_⟩
  rintro ⟨row|apart,same⟩
  · exact row
  have test : Contact.Agree Q k o k := fun t kt =>
    ⟨fun h => (zero t h).elim,fun h => (apart ⟨t,h,(same t kt).mpr h⟩).elim⟩
  have blank : ∀ t, ¬ Q k t := fun t h => zero t (((swap k).mp test t (ok t)).mp h)
  exact fun t => same t (.inr fun ⟨u,ku,_⟩ => blank u ku)


/-- Any common-output test is symmetric in its two inputs. It is
    enough that it represents (5) on the two orders involving o.
    No diagonal or totality condition on R is needed. -/
theorem blank_recognize (zero : ∀ t, ¬ Q o t)
    (toBlank : ∀ k, Contact.Agree Q k o k → ∃ u, R o u ∧ R k u)
    (fromBlank : ∀ k, (∃ u, R k u ∧ R o u) → Contact.Agree Q o k o) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  apply (blank_switch zero).mpr
  intro k
  constructor
  · intro same
    obtain ⟨u,ou,ku⟩ := toBlank k same
    exact fromBlank k ⟨u,ku,ou⟩
  exact fun same t _ => (same t (.inr fun ⟨u,ou,_⟩ => zero u ou)).symm

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBlankPoint
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Restrict to the diagonal and the order with the blank as the
    direction of comparison. -/
theorem blank_pre (share : ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) := by
  intro k x h
  exact share k x (h.elim (fun a => .inl a) (fun z => .inr (.inl z)))


/-- The equality on the diagonal and the two orders with a blank
    restricts the full common-output equality. On these pairs (4)
    is automatic. -/
theorem blank_restrict (share : ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) :
    ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) := by
  intro k x h
  have a : Contact.A Q k x := by
    rcases h with rfl|z|z
    · exact .inl (fun _ => Iff.rfl)
    · exact .inr (fun ⟨t,kt,_⟩ => z t kt)
    · exact .inr (fun ⟨t,_,xt⟩ => z t xt)
  exact ⟨fun same => (share k x).mp ⟨a,same⟩,fun hit => ((share k x).mpr hit).2⟩


/-- Point recognition is already available on the restricted test,
    before the marks are proved perpendicular. -/
theorem blank_point (zero : Origin Q o) (share : ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  exact blank_recognize (R := TestAt Q f e) zero
    (fun k => (share k o (.inr (.inr zero))).mp)
    (fun k => (share o k (.inr (.inl zero))).mpr)


/-- Once the motion exists, the output tests determine the entire
    common-output relation. The full set of comparisons follows
    from the diagonal and the two orders with a blank. -/
theorem blank_complete (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (share : ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u := by
  obtain ⟨run,o,zero⟩ := blank_start sym loop roots eq (blank_pre share)
  obtain ⟨fe,test⟩ := blank_restore sym loop ff roots eq (blank_pre share)
  have one : ∀ x, ∃ u, TurnAt Q f e x u := by
    intro x
    obtain ⟨u,xu⟩ := blank_total (blank_pre share) x
    exact ⟨u,(test x u).mp xu⟩
  intro k x
  apply ((blank_point zero share k x).symm.trans
    (spin_same sym loop run ff fe eq one x k)).trans
  exact ⟨fun ⟨u,xu,ku⟩ => ⟨u,blank_forget xu,blank_forget ku⟩,
    fun ⟨u,xu,ku⟩ => ⟨u,(test x u).mp xu,(test k u).mp ku⟩⟩


/-- Even when the last blank test fails, every answer of the shorter
    test is an answer of the earlier one, given the earlier totality. -/
theorem blank_convert (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u)
    (xu : TestAt Q f e x u) : TurnAt Q f e x u := by
  have reach := spin_reach sym loop run ff fe eq one
  refine ⟨xu.1,?_,xu.2⟩
  intro quiet t ft xt
  obtain ⟨_,_,p,h⟩ := (reach t (frame_direction.mpr (rw_align ft))).resolve_left
    (fun z => z x (sym _ _ xt))
  exact blank_unseen sym loop ff fe xu quiet _ _ t (repeat_paired.mpr p) h (sym _ _ xt)


/-- Common output of the shorter test is exactly equality of rows.
    No hypothesis relating an arbitrary point to the blank is needed. -/
theorem blank_same (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) (x k : X) :
    Contact.Row Q x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u := by
  apply (spin_same sym loop run ff fe eq one x k).trans
  exact ⟨fun ⟨u,xu,ku⟩ => ⟨u,blank_forget xu,blank_forget ku⟩,
    fun ⟨u,xu,ku⟩ => ⟨u,blank_convert sym loop run ff fe eq one xu,
      blank_convert sym loop run ff fe eq one ku⟩⟩


/-- The earlier conditions force the shorter test in the opposite direction. -/
theorem blank_reverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (h : ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) :
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u := by
  have one := spin_reflexive (fun k x a b => (h k x).mp ⟨a,b⟩)
  intro k x
  exact (h k x).trans ((spin_same sym loop run ff fe eq one x k).symm.trans
    (blank_same sym loop run ff fe eq one x k))


/-- The old and new criteria agree at fixed marks. This eliminates
    both the marked perpendicularity input and the reflection clause. -/
theorem blank_fixed (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    (∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) ↔ sx_quiet Q f e ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) := by
  constructor
  · intro share
    obtain ⟨fe,test⟩ := blank_restore sym loop ff roots eq (blank_pre share)
    have full := blank_complete sym loop ff roots eq share
    refine ⟨fe,fun k x => (full k x).trans ?_⟩
    exact ⟨fun ⟨u,xu,ku⟩ => ⟨u,(test x u).mp xu,(test k u).mp ku⟩,
      fun ⟨u,xu,ku⟩ => ⟨u,blank_forget xu,blank_forget ku⟩⟩
  rintro ⟨fe,h⟩
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  exact blank_restrict (blank_reverse sym loop run ff fe eq h)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBlankReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The new test itself is the perpendicular motion. -/
theorem blank_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    hs_perp_motion Q (TestAt Q f e) ∧ TestAt Q f e f e := by
  obtain ⟨run,_,_⟩ := blank_start sym loop roots eq share
  obtain ⟨fe,test⟩ := blank_restore sym loop ff roots eq share
  have one : ∀ x, ∃ u, TurnAt Q f e x u := fun x =>
    (blank_total share x).imp (fun u h => (test x u).mp h)
  obtain ⟨rot,across⟩ := spin_canonical sym loop run ff fe eq one
  refine ⟨⟨⟨blank_total share,?_,?_⟩,?_⟩,blank_forget across⟩
  · intro u
    obtain ⟨x,xu⟩ := rot.1.right u
    exact ⟨x,blank_forget xu⟩
  · intro x y u v xu yv
    exact rot.1.edge ((test x u).mp xu) ((test y v).mp yv)
  intro x u xu
  exact rot.2 x u ((test x u).mp xu)


/-- One step backward is three forward steps, with literal endpoints. -/
theorem blank_inverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∀ x y, TestAt Q f e x y ↔
      ∃ z u, TestAt Q f e y z ∧ TestAt Q f e z u ∧ TestAt Q f e u x := by
  obtain ⟨run,_,_⟩ := blank_start sym loop roots eq share
  obtain ⟨fe,test⟩ := blank_restore sym loop ff roots eq share
  have one : ∀ x, ∃ u, TurnAt Q f e x u := fun x =>
    (blank_total share x).imp (fun u h => (test x u).mp h)
  intro x y
  apply ((test x y).trans (spin_inverse sym loop run ff fe eq one)).trans
  exact ⟨fun ⟨z,u,yz,zu,ux⟩ => ⟨z,u,blank_forget yz,blank_forget zu,blank_forget ux⟩,
    fun ⟨z,u,yz,zu,ux⟩ => ⟨z,u,(test y z).mp yz,(test z u).mp zu,(test u x).mp ux⟩⟩


/-- Recover the original geometry using the column argument. Point
    recognition comes only from comparing both orders with the blank. -/
theorem blank_recover (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    DirectionTests Q e := by
  obtain ⟨sym,loop,roots,f,ff,eq,share⟩ := h
  obtain ⟨_,o,zero⟩ := blank_start sym loop roots eq (blank_pre share)
  obtain ⟨rot,across⟩ := blank_motion sym loop ff roots eq (blank_pre share)
  have col := (self_point_iff zero).mp (blank_point zero share)
  exact lift_column ⟨sym,loop,roots,_,f,rot,across,eq⟩
    (fun k ke miss => col k miss e ke)


/-- On the face with a self-contacting unit these tests characterize
    a kernel pair. The last test uses (5) only on the diagonal and
    when one argument is blank. -/
theorem blank_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) := by
  refine ⟨?_,fun h => contact_direction_iff.mp (blank_recover h)⟩
  intro sol
  obtain ⟨sym,loop,roots,f,ff,fe,eq,share⟩ := spin_recognition.mp sol
  exact ⟨sym,loop,roots,f,ff,eq,(blank_fixed sym loop ff roots eq).mpr ⟨fe,share⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBlankCriterion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The two tests used to obtain geometry are exactly availability
    and reflection of blank outputs. This equivalence holds on any
    symmetric relation. -/
theorem blank_flow (sym : ∀ x y, Q x y → Q y x) :
    (∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) ↔
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x := by
  refine ⟨fun share x => ⟨blank_total share x,
    fun _ xu z => blank_output sym share xu z⟩,?_⟩
  intro flow k x h
  rcases h with rfl|zero
  · obtain ⟨u,xu⟩ := (flow x).1
    exact ⟨fun _ => ⟨u,xu,xu⟩,fun _ _ _ => Iff.rfl⟩
  constructor
  · intro same
    have zx := (blank_read zero).mp same
    refine ⟨k,⟨fun t _ => zero t,?_⟩,blank_self sym zero⟩
    intro p q _ _ _ H G r i j ki _
    have zi := (sc_origin (repeat_paired.mp r) ki).mp zero
    exact ⟨fun h => (zi q h).elim,fun h => (zx j (sym _ _ h)).elim⟩
  rintro ⟨u,xu,ku⟩
  have zu : Origin Q u := fun t => (spin_quiet sym).mp ku.1 t
    (.inr (fun ⟨a,ka,_⟩ => zero a ka))
  exact (blank_read zero).mpr ((flow x).2 u xu zu)


/-- Separate the geometric tests from the test for point recovery. -/
theorem blank_geometry :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x := by
  constructor
  · rintro ⟨sym,loop,roots,f,ff,eq,h⟩
    exact ⟨sym,loop,roots,f,ff,eq,(blank_flow sym).mp h⟩
  rintro ⟨sym,loop,roots,f,ff,eq,h⟩
  exact ⟨sym,loop,roots,f,ff,eq,(blank_flow sym).mpr h⟩


/-- Comparing both orders is enough in the unit column at just
    one blank. The geometric proof has no need of this comparison
    until after the perpendicular motion has been constructed. -/
theorem blank_finish (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x)
    (zero : Origin Q o) (col : ∀ k, Q k e → (Contact.Agree Q k o k ↔ Contact.Agree Q o k o)) :
    DirectionTests Q e := by
  obtain ⟨sym,loop,roots,f,ff,eq,share⟩ := blank_geometry.mpr h
  obtain ⟨rot,across⟩ := blank_motion sym loop ff roots eq share
  refine lift_column ⟨sym,loop,roots,_,f,rot,across,eq⟩ ?_
  intro k ke miss
  have same : Contact.Agree Q k o k := fun t kt =>
    ⟨fun q => (zero t q).elim,fun q => (miss t kt q).elim⟩
  exact (blank_read zero).mp ((col k ke).mp same) e ke


/-- With the geometric tests fixed, exactly one question remains.
    Does (5) give the same answer for both orders with the blank? -/
theorem blank_frontier (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) :
    (∃ K L, rax_solution Q e K L) ↔
    ∀ o, Origin Q o → ∀ k, Contact.Agree Q k o k ↔ Contact.Agree Q o k o := by
  constructor
  · intro sol o zero
    exact (blank_switch zero).mp (self_point (contact_direction_iff.mpr ⟨h.2.1,sol⟩))
  intro swap
  obtain ⟨sym,loop,roots,f,_,eq,share⟩ := blank_geometry.mpr h
  obtain ⟨_,o,zero⟩ := blank_start sym loop roots eq share
  exact (contact_direction_iff.mp (blank_finish h zero (fun k _ => swap o zero k))).2


/-- One can specify the last test on a single column and obtain the
    entire point-recovery condition, both faces and all directions. -/
theorem blank_column :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) ∧
    (∃ o, Origin Q o ∧ ∀ k, Q k e → (Contact.Agree Q k o k ↔ Contact.Agree Q o k o)) := by
  constructor
  · intro sol
    obtain ⟨sym,loop,roots,f,ff,eq,share⟩ := blank_criterion.mp sol
    have pre := blank_pre share
    obtain ⟨_,o,zero⟩ := blank_start sym loop roots eq pre
    have geo := blank_geometry.mp ⟨sym,loop,roots,f,ff,eq,pre⟩
    exact ⟨geo,o,zero,fun k _ => (blank_frontier geo).mp sol.2 o zero k⟩
  rintro ⟨h,o,zero,col⟩
  exact contact_direction_iff.mp (blank_finish h zero col)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHStepRow
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Two rows which agree at the marks admit the same unit diagrams. -/
theorem step_input (ex : Contact.Agree Q e x y) (fx : Contact.Agree Q f x y)
    (h : LocalStep Q e f x u) : LocalStep Q e f y u := by
  obtain ⟨d,de,df,xu,a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,uw⟩ := h
  exact ⟨d,de,df,fun t ft => (fx t ft).symm.trans (xu t ft),
    a,b,c,w,ea,fun t et => (ex t et).symm.trans (xa t et),fb,ab,ce,bc,ew,wc,uw⟩


theorem step_output (h : LocalStep Q e f x u) (row : Contact.Row Q u v) :
    LocalStep Q e f x v := by
  obtain ⟨d,de,df,xu,a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,uw⟩ := h
  exact ⟨d,de,df,fun t ft => (xu t ft).trans (row t),
    a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,fun t et => (row t).symm.trans (uw t et)⟩


theorem step_total (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) : ∀ x, ∃ u, LocalStep Q e f x u :=
  fun x => ((rows x x).mp (fun _ => Iff.rfl)).imp (fun _ h => h.1)


theorem step_project (total : ∀ x, ∃ u, LocalStep Q e f x u) :
    ∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a := by
  intro x
  obtain ⟨_,_,_,_,_,a,_,_,_,ea,xa,_⟩ := total x
  exact ⟨a,ea,xa⟩


theorem step_both (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  intro x y ex fx
  obtain ⟨u,h⟩ := step_total rows x
  exact (rows x y).mpr ⟨u,h,step_input ex fx h⟩


theorem step_cancel (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) :
    ∀ {x y u v}, LocalStep Q e f x u → LocalStep Q e f y v → Contact.Row Q u v → Contact.Row Q x y :=
  fun {_ _ _ v} xu yv row => (rows _ _).mpr ⟨v,step_output xu row,yv⟩


/-- Necessity follows from the full comparison law. The converse
    will use only forward comparisons against silent references. -/
theorem step_restrict (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨total,all⟩ := lift_equality.mp eq
  refine ⟨?_,fun k x a u v _ _ same xu av => (all k x a u v xu av).mp same⟩
  intro x y
  constructor
  · intro row
    obtain ⟨u,xu⟩ := total x
    exact ⟨u,xu,step_input (fun t _ => row t) (fun t _ => row t) xu⟩
  rintro ⟨u,xu,yu⟩
  exact (Contact.whole Q x y).mpr fun k =>
    (all k x y u u xu yu).mpr (fun _ _ => Iff.rfl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHStepAccess
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

theorem step_start (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    Contact.Reproduce Q e ∧ ∃ o, Origin Q o := by
  obtain ⟨j,ej⟩ := blank_total share e
  have quiet := (spin_quiet sym).mp ej.1
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => blank_output sym share ej (fun t => quiet t (all t)) e loop
  have run := (lift_square sym loop off).mpr roots
  obtain ⟨o,eo,jo⟩ := step_project total j
  refine ⟨run,o,?_⟩
  rcases contact_reach sym loop run (frame_direction.mp eo) with z|⟨_,_,p,h⟩
  · exact z
  obtain ⟨v,ev⟩ := p.2.1.1 e
  have a := frame_direction.mpr (p.2.1.aligned ev)
  exact (quiet v a ((jo v a).mpr ((p.2.2 h ev).mp loop))).elim


/-- A live output at the blank, before any transport of comparisons. -/
theorem step_live (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) (ff : Q f f)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∃ w r, Q w e ∧ sx_quiet Q f w ∧ LocalStep Q e f o r ∧
      sx_quiet Q f r ∧ ¬ Origin Q r := by
  obtain ⟨r,h⟩ := step_total rows o
  have step := h
  obtain ⟨d,de,df,or',a,b,w,u,ea,oa,fb,ab,we,bw,eu,uw,ru⟩ := h
  have projected {a b : X} (z : Origin Q b) (ea : Contact.A Q e a)
      (oa : Contact.Agree Q e b a) : Origin Q a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,x⟩
    · exact z
    obtain ⟨t,et⟩ := p.2.1.1 e
    exact (z t ((oa t (frame_direction.mpr (p.2.1.aligned et))).mpr
      ((p.2.2 x et).mp loop))).elim
  have za := projected zero ea oa
  have reach := blank_access sym zero (fun t h => blank_output sym share h zero)
  have zb := blank_axis_zero sym reach df fb ((spin_quiet sym).mpr
    (fun t dt bt => za t ((ab t dt).mpr bt)))
  have fw : sx_quiet Q f w := (spin_quiet sym).mpr
    (fun t ft wt => zb t ((bw t ft).mpr wt))
  refine ⟨w,r,we,fw,step,(spin_quiet sym).mpr (fun t ft rt => zero t ((or' t ft).mpr rt)),?_⟩
  intro z
  have zu := projected z eu ru
  have dw : sx_quiet Q d w := (spin_quiet sym).mpr fun t dt wt => zu t ((uw t dt).mpr wt)
  have fd := blank_unique (blank_total share) ff df we fw dw
  exact blank_apart sym loop ff zero (step_both rows) share ((fd e).mpr de)


theorem step_scale (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (we : Q w e) (fw : sx_quiet Q f w) (fx : sx_quiet Q f x) (live : ¬ Origin Q x) :
    ∃ H G, sc_pair Q H G ∧ H x w := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (step_project (step_total rows)) x with ex|⟨t,et,xt⟩
  · exact (live (blank_both sym zero (step_both rows) ex fx)).elim
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z x (sym _ _ xt))
  obtain ⟨b,bx⟩ := p.2.1.2.1 x
  have be := sym _ _ ((p.2.2 h bx).mpr (sym _ _ xt))
  have q := rb_shift_back (sc_swap sym p)
  have fb := (spin_quiet sym).mp (oc_quiet sym q bx fx)
  have bw := step_both rows b w ((frame_directional sym).mpr (rb_shift_meet sym be we))
    (fun i fi => ⟨fun a => (fb i fi a).elim,fun a => ((spin_quiet sym).mp fw i fi a).elim⟩)
  obtain ⟨_,r',sat⟩ := ge_saturate q
  exact ⟨_,_,r',sat _ _ _ bx bw⟩


theorem step_across (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) (ff : Q f f)
    (we : Q w e) (fw : sx_quiet Q f w) (ej : TestAt Q f e e j) (fv : TestAt Q f e f v)
    (p : sc_pair Q H G) (ft : H f t) (et : Q e t) :
    ∃ b, sx_quiet Q e b ∧ Q b v := by
  have vw := (fv.2 f w ff we fw Eq Eq (repeat_paired.mpr (sc_refl Q)) v f rfl rfl).mpr ff
  obtain ⟨_,_,a,vw'⟩ := step_scale sym loop run zero rows we fw fv.1 (fun z => z w vw)
  obtain ⟨i,ji⟩ := p.1.1 j
  have iw := (ej.2 f w ff we fw _ _ (repeat_paired.mpr p) i t ji ft).mpr (sym _ _ et)
  obtain ⟨b,bi⟩ := a.2.1.2.1 i
  have eb := oc_quiet sym (rb_shift_back (sc_swap sym a)) bi (oc_quiet sym p ji ej.1)
  exact ⟨b,eb,sym _ _ ((a.2.2 vw' bi).mpr (sym _ _ iw))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHStepForward
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Auxiliary property of changes used in this proof. Only the second
    input has to be silent at f. The direction has to contact e. -/
def StepForward (Q : X → X → Prop) (e f : X) (M : X → X → Prop) :=
  (∀ x, ∃ u, M x u) ∧
  (∀ {k x a u v}, Q k e → sx_quiet Q f a → M x u → M a v →
    Same Q k x a → Same Q k u v) ∧
  ∀ {x y}, M x y → Same Q f x y


theorem step_forward (sym : ∀ x y, Q x y → Q y x) (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (ax : ∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    StepForward Q e f (LocalStep Q e f) := by
  refine ⟨step_total rows,?_,?_⟩
  · intro k x a u v ke fa xu av h
    exact (frame_directional sym).mp (ax k x a u v ke fa ((frame_directional sym).mpr h) xu av)
  rintro x y ⟨_,_,_,same,_⟩
  exact (frame_directional sym).mp same


theorem step_conjugate (sym : ∀ x y, Q x y → Q y x)
    (m : StepForward Q e f M) (p : sc_pair Q H G) :
    StepForward Q e f (fun x y => ∃ a b, H a x ∧ M a b ∧ H b y) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨a,ax⟩ := p.1.2.1 x
    obtain ⟨b,ab⟩ := m.1 a
    obtain ⟨y,by'⟩ := p.1.1 b
    exact ⟨y,a,b,ax,ab,by'⟩
  · rintro k x y u v ke fy ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩ h
    exact hs_pair_same sym (rb_shift_back p) bu dv
      (m.2.1 ke (oc_quiet sym (rb_shift_back p) cy fy) ab cd (hs_pair_same sym p ax cy h))
  rintro x y ⟨a,b,ax,ab,by'⟩
  exact hs_pair_same sym (rb_shift_back p) ax by' (m.2.2 ab)


theorem step_silent (m : StepForward Q e f M) (h : M x u)
    (fx : sx_quiet Q f x) : sx_quiet Q f u :=
  fun t ft ut => fx t ft ((m.2.2 h t ft).mpr ut)


theorem step_travel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (ax : ∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (we : Q w e) (fw : sx_quiet Q f w) (step : LocalStep Q e f o r)
    (fr : sx_quiet Q f r) (live : ¬ Origin Q r) :
    ∃ N, StepForward Q e f N ∧ N o w ∧
      ∀ {x y u v}, N x u → N y v → Contact.Row Q u v → Contact.Row Q x y := by
  obtain ⟨_,_,p,rw⟩ := step_scale sym loop run zero rows we fw fr live
  obtain ⟨_,q,h,oo⟩ := lift_keep_blank zero p rw
  refine ⟨_,step_conjugate sym (step_forward sym rows ax) q,⟨o,r,oo,step,h⟩,?_⟩
  rintro x y u v ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩ same
  have bd := rw_pair_congr (rb_shift_back q) bu dv same
  exact rw_pair_congr q ax cy (step_cancel rows ab cd bd)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHStepCross
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

theorem step_cross (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : StepForward Q e f N) (ow : N o w)
    (we : Q w e) (qe : Q q e) (qv : Q q v)
    (ez : sx_quiet Q e z) (same : Same Q f z q) : ∃ y, N z y ∧ Q y v := by
  obtain ⟨y,zy⟩ := m.1 z
  have zo : Same Q e z o := fun t et =>
    ⟨fun h => (ez t et h).elim,fun h => (zero t h).elim⟩
  have yw := m.2.1 loop (fun t _ => zero t) zy ow zo
  have wq := rb_shift_meet sym we qe
  have yq := both y q
    ((frame_directional sym).mpr (fun t et => (yw t et).trans (wq t et)))
    ((frame_directional sym).mpr (fun t ft => (m.2.2 zy t ft).symm.trans (same t ft)))
  exact ⟨y,zy,(yq v).mpr qv⟩


/-- Move a comparison to w, where the forward test is available.
    A common contact then identifies the output row. Only row
    cancellation is used to return to the input. -/
theorem step_block (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (m : StepForward Q e f N) (ow : N o w)
    (cancel : ∀ {x y u v}, N x u → N y v → Contact.Row Q u v → Contact.Row Q x y)
    (scale : ∀ x, sx_quiet Q f x → ¬ Origin Q x → ∃ H G, sc_pair Q H G ∧ H x w)
    (we : Q w e) (fw : sx_quiet Q f w) (fv : sx_quiet Q f v)
    (wv : Q w v) (zy : N z y) (yv : Q y v) (bv : Q b v)
    (p : sc_pair Q H G) (bz : H b z) : False := by
  obtain ⟨a,wa⟩ := p.1.1 w
  have fa := oc_quiet sym p wa fw
  have za := hs_pair_same sym (rb_shift_back p) bz wa (rb_shift_meet sym bv wv)
  obtain ⟨_,_,q,vw⟩ := scale v fv (fun h => h w (sym _ _ wv))
  obtain ⟨u,au⟩ := m.1 a
  have yu := rsl_read sym (rb_shift_back q) vw
    (m.2.1 we fa zy au (rsl_read sym q vw za))
  have uv := ((frame_directional sym).mpr yu v (.inl (fun _ => Iff.rfl))).mp yv
  obtain ⟨_,_,r,uw⟩ := scale u (step_silent m au fa) (fun h => h v uv)
  have ao := cancel au ow (ge_touch (r.1.aligned uw) uv wv)
  exact (sc_origin p wa).mpr (fun t at' => zero t ((ao t).mp at')) e we


theorem step_exclude (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : StepForward Q e f N) (ow : N o w)
    (cancel : ∀ {x y u v}, N x u → N y v → Contact.Row Q u v → Contact.Row Q x y)
    (scale : ∀ x, sx_quiet Q f x → ¬ Origin Q x → ∃ H G, sc_pair Q H G ∧ H x w)
    (fw : sx_quiet Q f w) (fv : sx_quiet Q f v)
    (reach : ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t)
    (we : Q w e) (qe : Q q e) (wv : Q w v) (qv : Q q v)
    (eb : sx_quiet Q e b) (bv : Q b v) : sx_quiet Q f q := by
  intro a fa qa
  apply reach a (frame_direction.mpr (rw_align fa)) (fun z => z q (sym _ _ qa))
  rintro ⟨_,_,p,h⟩
  have fb : sx_quiet Q f b := by
    intro i fi bi
    apply reach i (frame_direction.mpr (rw_align fi)) (fun z => z b (sym _ _ bi))
    rintro ⟨_,_,r',k⟩
    have pair := sc_join (rb_shift_back r') p
    obtain ⟨z,bz⟩ := pair.2.1.1 b
    have za := sym _ _ ((pair.2.2 ⟨f,k,h⟩ bz).mp (sym _ _ bi))
    have fz := rsl_read sym (rb_shift_back p) h (rb_shift_meet sym za qa)
    have ez := oc_quiet sym (sc_swap sym pair) bz eb
    obtain ⟨y,zy,yv⟩ := step_cross sym loop zero both m ow we qe qv ez fz
    exact step_block sym zero m ow cancel scale we fw fv wv zy yv bv (sc_swap sym pair) bz
  exact blank_both sym zero both eb fb v bv


/-- The two marks are perpendicular before any reverse test. -/
theorem step_marks (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (ax : ∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) (ff : Q f f)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) : sx_quiet Q f e := by
  obtain ⟨w,r,we,fw,step,fr,live⟩ := step_live sym loop run zero rows ff share
  obtain ⟨_,m,ow,cancel⟩ := step_travel sym loop run zero rows ax we fw step fr live
  have reach := blank_access sym zero (fun t h => blank_output sym share h zero)
  have one := blank_total share
  obtain ⟨v,fv⟩ := one f
  obtain ⟨j,ej⟩ := one e
  have vw := (fv.2 f w ff we fw Eq Eq (repeat_paired.mpr (sc_refl Q)) v f rfl rfl).mpr ff
  intro t ft et
  apply reach t (frame_direction.mpr (rw_align ft)) (fun z => z e (sym _ _ et))
  rintro ⟨_,_,a,h⟩
  obtain ⟨b,eb,bv⟩ := step_across sym loop run zero rows ff we fw ej fv a h et
  have all : ∀ p q, Q p f → Q q e → sx_quiet Q p q → Contact.Row Q f p := by
    intro p q pf qe pq
    have vq := (fv.2 p q pf qe pq Eq Eq (repeat_paired.mpr (sc_refl Q)) v p rfl rfl).mpr pf
    have fq := step_exclude sym loop zero (step_both rows) m ow cancel
      (fun _ => step_scale sym loop run zero rows we fw) fw fv.1 reach
      we qe (sym _ _ vw) (sym _ _ vq) eb bv
    have qw := step_both rows q w ((frame_directional sym).mpr (rb_shift_meet sym qe we))
      ((frame_directional sym).mpr fun i fi =>
        ⟨fun h => (fq i fi h).elim,fun h => (fw i fi h).elim⟩)
    have pw : sx_quiet Q p w := fun i pi wi => pq i pi ((qw i).mpr wi)
    exact blank_unique one ff pf we fw pw
  exact blank_output sym share (blank_collapse sym zero all fw) zero e we

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHStepAxes
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

theorem step_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) (fe : sx_quiet Q f e) :
    sx_quiet Q f x ↔ Contact.A Q e x := by
  have all (a : X) (ea : Contact.A Q e a) : sx_quiet Q f a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
    · exact fun t _ => z t
    exact oc_quiet sym p h fe
  refine ⟨?_,all x⟩
  intro miss
  obtain ⟨a,ea,xa⟩ := step_project (step_total rows) x
  have same : Same Q f a x := fun t ft =>
    ⟨fun h => (all a ea t ft h).elim,fun h => (miss t ft h).elim⟩
  have row := step_both rows a x (fun t et => (xa t et).symm) ((frame_directional sym).mpr same)
  exact frame_direction.mpr (am_along (frame_direction.mp ea) row)


theorem step_visible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) (ff : Q f f) (fe : sx_quiet Q f e)
    (xu : TurnAt Q f e x u) :
    sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (step_project (step_total rows)) u with z|⟨t,et,ut⟩
  · exact .inl (xu.2.1 z)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z u (sym _ _ ut))
  obtain ⟨i,xi⟩ := p.1.1 x
  have m := raw_transpose sym (spin_reference ff loop fe xu)
  exact .inr ⟨_,_,i,p,xi,(m _ _ (repeat_paired.mpr p) t i h xi).mp (sym _ _ ut)⟩


theorem step_unit (loop : Q e e) (zero : Origin Q o) (sym : ∀ x y, Q x y → Q y x)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (fe : sx_quiet Q f e) : LocalStep Q e f o e := by
  have eo : Contact.A Q e o := .inr fun ⟨t,_,ot⟩ => zero t ot
  have oe : Contact.Agree Q f o e := fun t ft =>
    ⟨fun q => (zero t q).elim,fun q => ((spin_quiet sym).mp fe t ft q).elim⟩
  obtain ⟨_,d,de,df,_⟩ := total e
  exact ⟨d,de,df,oe,o,o,e,e,eo,(fun _ _ => Iff.rfl),
    .inr (fun ⟨t,_,ot⟩ => zero t ot),(fun _ _ => Iff.rfl),loop,oe,
    .inl (fun _ => Iff.rfl),(fun _ _ => Iff.rfl),(fun _ _ => Iff.rfl)⟩


/-- A silent e reading is a blank or a paired image of f. -/
theorem step_transverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) (ff : Q f f)
    (fe : sx_quiet Q f e) (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f) (ex : sx_quiet Q e x) :
    Origin Q x ∨ ∃ H G, sc_pair Q H G ∧ H f x := by
  have ef := spin_reciprocal sym loop run fe
  rcases vis x with fx|⟨_,_,b,p,h,bf⟩
  · have ea := (step_axis sym loop run rows fe).mp fx
    rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
    · exact .inl z
    exact ((oc_quiet sym (rb_shift_back p) h ex) e (.inl rfl) loop).elim
  have eb := oc_quiet sym p h ex
  have row := step_both rows b f
    (fun t et => ⟨fun a => ((spin_quiet sym).mp eb t et a).elim,
      fun a => ((spin_quiet sym).mp ef t et a).elim⟩)
    ((frame_directional sym).mpr (rb_shift_meet sym bf ff))
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact .inr ⟨_,_,rb_shift_back q,sat _ _ _ h row⟩


/-- The f reading can always be represented by an e-silent point. -/
theorem step_other (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (ff : Q f f)
    (fe : sx_quiet Q f e) (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f) (x : X) :
    ∃ b, sx_quiet Q e b ∧ Same Q f x b := by
  rcases vis x with fx|⟨_,_,i,p,h,hit⟩
  · exact ⟨o,fun t _ => zero t,fun t ft =>
      ⟨fun q => (fx t ft q).elim,fun q => (zero t q).elim⟩⟩
  obtain ⟨b,bf⟩ := p.1.2.1 f
  exact ⟨b,oc_quiet sym (rb_shift_back p) bf (spin_reciprocal sym loop run fe),
    hs_pair_same sym p h bf (rb_shift_meet sym hit ff)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHStepProxy
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A comparison with an e-silent point can be reproduced on the
    other axis using just one paired change. -/
theorem step_ref (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (fe : sx_quiet Q f e) (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f) (ff : Q f f) (ke : Q k e)
    (ex : sx_quiet Q e x) : ∃ a, sx_quiet Q f a ∧ Same Q k x a := by
  have fo : sx_quiet Q f o := fun t _ => zero t
  rcases step_transverse sym loop run rows ff fe vis ex with z|⟨_,_,r,h⟩
  · exact ⟨o,fo,fun t _ => ⟨fun a => (z t a).elim,fun a => (zero t a).elim⟩⟩
  rcases vis k with fk|⟨_,_,i,p,ki,hit⟩
  · have ek := (step_axis sym loop run rows fe).mp fk
    obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp ek)).resolve_left
      (fun z => z e ke)
    exact ⟨o,fo,rsl_read sym p h (fun t et =>
      ⟨fun a => (ex t et a).elim,fun a => (zero t a).elim⟩)⟩
  obtain ⟨t,tf⟩ := p.2.1.2.1 f
  have tk := sym _ _ ((p.2.2 ki tf).mpr hit)
  have q := sc_join (sc_swap sym p) r
  obtain ⟨a,ea⟩ := q.1.1 e
  exact ⟨a,oc_quiet sym q ea fe,hs_pair_same sym (rb_shift_back q)
    ⟨f,tf,h⟩ ea (rb_shift_meet sym tk (sym _ _ ke))⟩


/-- Every row meeting e is the row of a step from the transverse axis.
    Only the forward comparison with the blank at e is needed here. -/
theorem step_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (fe : sx_quiet Q f e) (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f) (ff : Q f f)
    (m : StepForward Q e f (LocalStep Q e f)) (ke : Q k e) (xe : Q x e) :
    ∃ a, sx_quiet Q f a ∧ Same Q k x a := by
  obtain ⟨b,eb,xb⟩ := step_other sym loop run zero ff fe vis x
  obtain ⟨a,fa,ba⟩ := step_ref sym loop run zero rows fe vis ff ke eb
  obtain ⟨u,bu⟩ := m.1 b
  obtain ⟨v,av⟩ := m.1 a
  have oe := step_unit loop zero sym m.1 fe
  have ue := m.2.1 loop (fun t _ => zero t) bu oe
    (fun t et => ⟨fun h => (eb t et h).elim,fun h => (zero t h).elim⟩)
  have ex := rb_shift_meet sym loop xe
  have ux := step_both rows u x
    ((frame_directional sym).mpr (fun t et => (ue t et).trans (ex t et)))
    ((frame_directional sym).mpr (fun t ft =>
      (m.2.2 bu t ft).symm.trans (xb t ft).symm))
  exact ⟨v,step_silent m av fa,fun t kt => (ux t).symm.trans (m.2.1 ke fa bu av ba t kt)⟩


/-- Supply a reference for every input. The two alternatives are
    obtained constructively from the e projection in the unit diagram. -/
theorem step_proxy (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (fe : sx_quiet Q f e) (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f) (ff : Q f f)
    (m : StepForward Q e f (LocalStep Q e f)) : ∀ k, Q k e → ∀ x, ∃ a, sx_quiet Q f a ∧ Same Q k x a := by
  intro k ke x
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
    (step_project m.1) x with ex|⟨t,et,xt⟩
  · exact step_ref sym loop run zero rows fe vis ff ke ex
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z x (sym _ _ xt))
  obtain ⟨y,yx⟩ := p.2.1.2.1 x
  have ye := sym _ _ ((p.2.2 h yx).mpr (sym _ _ xt))
  obtain ⟨a,fa,ya⟩ := step_hit sym loop run zero rows fe vis ff m ke ye
  obtain ⟨b,ab⟩ := p.2.1.1 a
  have q := sc_swap sym p
  exact ⟨b,oc_quiet sym q ab fa,hs_pair_same sym (rb_shift_back q) yx ab ya⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHStepReflect
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- At a direction meeting e, use two silent representatives. A
    comparison of their outputs identifies whole rows on the axis.
    Cancelling that row equality provides the reverse implication. -/
theorem step_reflect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) (fe : sx_quiet Q f e)
    (m : StepForward Q e f (LocalStep Q e f))
    (proxy : ∀ k, Q k e → ∀ x, ∃ a, sx_quiet Q f a ∧ Same Q k x a) :
    ∀ {k x y u v}, Q k e → LocalStep Q e f x u → LocalStep Q e f y v →
      (Same Q k x y ↔ Same Q k u v) := by
  intro k x y u v ke xu yv
  obtain ⟨a,fa,xa⟩ := proxy k ke x
  obtain ⟨b,fb,yb⟩ := proxy k ke y
  obtain ⟨c,ac⟩ := m.1 a
  obtain ⟨d,bd⟩ := m.1 b
  have uc := m.2.1 ke fa xu ac xa
  have vd := m.2.1 ke fb yv bd yb
  constructor
  · intro xy
    have ab : Same Q k a b := fun t kt =>
      (xa t kt).symm.trans ((xy t kt).trans (yb t kt))
    have cd := m.2.1 ke fb ac bd ab
    exact fun t kt => (uc t kt).trans ((cd t kt).trans (vd t kt).symm)
  intro uv
  have cd : Same Q k c d := fun t kt =>
    (uc t kt).symm.trans ((uv t kt).trans (vd t kt))
  have ec := (step_axis sym loop run rows fe).mp (step_silent m ac fa)
  have ed := (step_axis sym loop run rows fe).mp (step_silent m bd fb)
  have row := early_conj_line sym loop run (sym _ _ ke)
    (frame_direction.mp ec) (frame_direction.mp ed) cd
  have ab := step_cancel rows ac bd row
  exact fun t kt => (xa t kt).trans ((ab t).trans (yb t kt).symm)


/-- At a blank, (5) reads the whole row. Its forward implication
    follows from the two marks, even for different outputs at one input. -/
theorem step_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (m : StepForward Q e f (LocalStep Q e f)) (direct : ∀ {k x y u v}, Q k e → LocalStep Q e f x u → LocalStep Q e f y v →
      (Same Q k x y ↔ Same Q k u v))
    (zero : Origin Q k) (xu : LocalStep Q e f x u) (yv : LocalStep Q e f y v) :
    Same Q k x y ↔ Same Q k u v := by
  have all (t : X) : Contact.A Q k t := .inr fun ⟨i,ki,_⟩ => zero i ki
  constructor
  · intro xy
    have row : Contact.Row Q x y := fun t => (frame_directional sym).mpr xy t (all t)
    have euv := (direct loop xu yv).mp (fun t _ => row t)
    have fuv : Same Q f u v := fun t ft =>
      (m.2.2 xu t ft).symm.trans ((row t).trans (m.2.2 yv t ft))
    have uv := step_both rows u v ((frame_directional sym).mpr euv)
      ((frame_directional sym).mpr fuv)
    exact fun t _ => uv t
  intro uv
  have xy := step_cancel rows xu yv (fun t => (frame_directional sym).mpr uv t (all t))
  exact fun t _ => xy t


/-- Every other direction is reached either from f or from a point
    contacting e. Paired changes carry comparisons in both directions. -/
theorem step_all (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) (ff : Q f f) (fe : sx_quiet Q f e) (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f)
    (m : StepForward Q e f (LocalStep Q e f)) (direct : ∀ {k x y u v}, Q k e → LocalStep Q e f x u → LocalStep Q e f y v →
      (Same Q k x y ↔ Same Q k u v))
    (xu : LocalStep Q e f x u) (yv : LocalStep Q e f y v) : Same Q k x y ↔ Same Q k u v := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (step_project m.1) k with ek|⟨t,et,kt⟩
  · rcases step_transverse sym loop run rows ff fe vis ek with z|⟨_,_,p,h⟩
    · exact step_blank sym loop rows m direct z xu yv
    have xf := m.2.2 xu
    have yf := m.2.2 yv
    constructor
    · intro xy
      have a := rsl_read sym (rb_shift_back p) h xy
      exact rsl_read sym p h (fun t ft => (xf t ft).symm.trans ((a t ft).trans (yf t ft)))
    intro uv
    have a := rsl_read sym (rb_shift_back p) h uv
    exact rsl_read sym p h (fun t ft => (xf t ft).trans ((a t ft).trans (yf t ft).symm))
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z k (sym _ _ kt))
  obtain ⟨i,ik⟩ := p.2.1.2.1 k
  have ie := sym _ _ ((p.2.2 h ik).mpr (sym _ _ kt))
  have q := sc_swap sym p
  exact ⟨fun xy => rsl_read sym q ik ((direct ie xu yv).mp (rsl_read sym (rb_shift_back q) ik xy)),
    fun uv => rsl_read sym q ik ((direct ie xu yv).mpr (rsl_read sym (rb_shift_back q) ik uv))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHStepReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Recover the full two-sided unit law for the original marks e,f. -/
theorem step_restore (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (ax : ∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    sx_quiet Q f e ∧ (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) := by
  obtain ⟨run,o,zero⟩ := step_start sym loop roots (step_total rows) share
  have fe := step_marks sym loop run zero rows ax ff share
  have vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f := by
    intro x
    obtain ⟨u,xu⟩ := blank_total share x
    exact step_visible sym loop run rows ff fe ((blank_test sym loop ff fe zero share x u).mp xu)
  have m := step_forward sym rows ax
  have proxy := step_proxy sym loop run zero rows fe vis ff m
  have direct : ∀ {k x y u v}, Q k e → LocalStep Q e f x u → LocalStep Q e f y v →
      (Same Q k x y ↔ Same Q k u v) := step_reflect sym loop run rows fe m proxy
  refine ⟨fe,lift_equality.mpr ⟨m.1,?_⟩⟩
  intro k x y u v xu yv
  have eq := step_all (k:=k) sym loop run rows ff fe vis m direct xu yv
  exact (frame_directional sym).trans (eq.trans (frame_directional sym).symm)


/-- The reduction applies even before requiring point recognition. -/
theorem step_equivalence :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x := by
  constructor
  · rintro ⟨sym,loop,roots,f,ff,eq,flow⟩
    obtain ⟨rows,ax⟩ := step_restrict eq
    exact ⟨sym,loop,roots,f,ff,rows,ax,flow⟩
  rintro ⟨sym,loop,roots,f,ff,rows,ax,flow⟩
  have eq := (step_restore sym loop ff roots rows ax ((blank_flow sym).mpr flow)).2
  exact ⟨sym,loop,roots,f,ff,eq,flow⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHStepPoint
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
variable {X : Type} {Q : X → X → Prop} {x y k o : X}

/-- Apply (4) and (5) to the same candidate x and reference k. -/
def PointReturn (Q : X → X → Prop) (x k : X) :=
  Contact.A Q k x ∧ Contact.Agree Q k x k


theorem step_refl (Q : X → X → Prop) (k : X) : PointReturn Q k k :=
  ⟨.inl (fun _ => Iff.rfl),fun _ _ => Iff.rfl⟩


/-- On a reflexive table the test at k itself supplies a common
    contact. In (4) only row equality remains possible. -/
theorem step_reflexive (loops : ∀ k, Q k k) :
    ∀ x k, PointReturn Q x k ↔ Contact.Row Q x k := by
  intro x k
  refine ⟨?_,fun row => ⟨.inl row,fun t _ => row t⟩⟩
  rintro ⟨row|apart,same⟩
  · exact row
  exact (apart ⟨k,loops k,(same k (.inl (fun _ => Iff.rfl))).mpr (loops k)⟩).elim


/-- The second application always gives equality of the first table's rows. -/
theorem step_twice (Q : X → X → Prop) :
    ∀ x k, PointReturn (PointReturn Q) x k ↔ Contact.Row (PointReturn Q) x k :=
  step_reflexive (step_refl Q)


/-- A table of row equalities is already fixed. -/
theorem step_rows_fixed {R : X → X → Prop} (h : ∀ x k, Q x k ↔ Contact.Row R x k) :
    ∀ x k, PointReturn Q x k ↔ Q x k := by
  have refl (k : X) := (h k k).mpr (fun _ => Iff.rfl)
  intro x k
  apply (step_reflexive refl x k).trans
  refine ⟨fun row => (row k).mpr (refl k),?_⟩
  intro xk t
  have same := (h x k).mp xk
  exact (h x t).trans (Iff.trans
    ⟨fun xt i => (same i).symm.trans (xt i),fun kt i => (same i).trans (kt i)⟩
    (h k t).symm)


/-- With a blank, exact return after one application characterizes
    recognition of all original rows. No symmetry of Q is needed. -/
theorem step_fixed (zero : ∀ t, ¬ Q o t) :
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ↔
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) := by
  constructor
  · intro fixed
    apply (blank_switch zero).mpr
    intro k
    have flip (x y : X) (h : PointReturn Q x y) : PointReturn Q y x := by
      have row := (step_twice Q x y).mp ((fixed x y).mpr h)
      exact (fixed y x).mp ((step_twice Q y x).mpr (fun t => (row t).symm))
    exact ⟨fun h => (flip o k ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),h⟩).2,
      fun h => (flip k o ⟨.inr (fun ⟨t,ot,_⟩ => zero t ot),h⟩).2⟩
  intro point
  exact step_rows_fixed (R:=Q) (fun x k => (point k x).symm)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCancelAccess
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Only a blank answer on the f direction needs to be reflected.
    If all tests were on e, there could be no perpendicular pair,
    so even f could return the blank. -/
theorem cancel_start (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (one : ∀ x, ∃ u, TestAt Q f e x u)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) :
    Contact.Reproduce Q e ∧ ∃ o, Origin Q o := by
  obtain ⟨j,ej⟩ := one e
  have quiet := (spin_quiet sym).mp ej.1
  have off : ¬ ∀ t, Contact.A Q e t := by
    intro all
    have z : Origin Q j := fun t => quiet t (all t)
    have fj : TestAt Q f e f j := by
      refine ⟨fun t _ => z t,?_⟩
      intro p q _ qe pq
      exact ((spin_quiet sym).mp pq e
        (frame_direction.mpr (total_aligned_flip (frame_direction.mp (all p)))) qe).elim
    exact back f j (.inl (fun _ => Iff.rfl)) fj z f ff
  have run := (lift_square sym loop off).mpr roots
  obtain ⟨o,eo,jo⟩ := step_project total j
  refine ⟨run,o,?_⟩
  rcases contact_reach sym loop run (frame_direction.mp eo) with z|⟨_,_,p,h⟩
  · exact z
  obtain ⟨v,ev⟩ := p.2.1.1 e
  have a := frame_direction.mpr (p.2.1.aligned ev)
  exact (quiet v a ((jo v a).mpr ((p.2.2 h ev).mp loop))).elim


/-- A test along f that cannot be reached would give a blank answer. -/
theorem cancel_access (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) :
    ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t := by
  intro t ft live miss
  apply live
  refine back t o ft ?_ zero
  refine ⟨fun b _ => zero b,?_⟩
  intro p q pf _ _ H G h a i oa pi
  have pair := repeat_paired.mp h
  have z := (sc_origin pair oa).mp zero
  refine ⟨fun aq => (z q aq).elim,?_⟩
  intro it
  obtain ⟨b,bt⟩ := pair.2.1.2.1 t
  have bf := (pair.2.1.2.2 bt f).mpr (frame_direction.mp ft)
  have bp := sym _ _ ((pair.2.2 pi bt).mpr it)
  have fb := ge_touch bf (sym _ _ pf) bp
  obtain ⟨g,fg⟩ := pair.2.1.1 f
  obtain ⟨_,s,sat⟩ := ge_saturate (sc_swap sym pair)
  exact (miss ⟨_,_,s,sat _ _ _ fg (rw_pair_congr (sc_swap sym pair) fg bt fb)⟩).elim


/-- The same restricted test suffices for the implication on silent inputs. -/
theorem cancel_turn (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e) (zero : Origin Q o)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x)
    (xu : TestAt Q f e x u) : TurnAt Q f e x u := by
  refine ⟨xu.1,?_,xu.2⟩
  intro quiet
  have miss := blank_unseen sym loop ff fe xu quiet
  intro t ft xt
  have a := frame_direction.mpr (rw_align ft)
  exact back t o a (blank_hidden sym zero miss a xt) zero x (sym _ _ xt)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCancelOutput
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Keeping both readings of an output keeps the entire diagram. -/
theorem cancel_replace (h : LocalStep Q e f x u) (eu : Contact.Agree Q e u v)
    (fu : Contact.Agree Q f u v) : LocalStep Q e f x v := by
  obtain ⟨d,de,df,xu,a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,uw⟩ := h
  exact ⟨d,de,df,fun t ft => (xu t ft).trans (fu t ft),
    a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,fun t et => (eu t et).symm.trans (uw t et)⟩


theorem cancel_forward (sym : ∀ x y, Q x y → Q y x) (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (ax : ∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    StepForward Q e f (LocalStep Q e f) := by
  refine ⟨total,?_,?_⟩
  · intro k x a u v ke fa xu av h
    exact (frame_directional sym).mp (ax k x a u v ke fa ((frame_directional sym).mpr h) xu av)
  rintro x y ⟨_,_,_,same,_⟩
  exact (frame_directional sym).mp same


theorem cancel_visible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ff : Q f f) (fe : sx_quiet Q f e)
    (one : ∀ x, ∃ u, TestAt Q f e x u)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) :
    ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f := by
  intro x
  obtain ⟨u,h⟩ := one x
  have xu := cancel_turn sym loop ff fe zero back h
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (step_project total) u with z|⟨t,et,ut⟩
  · exact .inl (xu.2.1 z)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z u (sym _ _ ut))
  obtain ⟨i,xi⟩ := p.1.1 x
  have m := raw_transpose sym (spin_reference ff loop fe xu)
  exact .inr ⟨_,_,i,p,xi,(m _ _ (repeat_paired.mpr p) t i h xi).mp (sym _ _ ut)⟩


/-- A point which has no contact with any row meeting e must be
    blank. Indeed (4) puts it on e and every live point there can
    be rescaled to e. -/
theorem cancel_unseen (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (silent : ∀ k, Q k e → sx_quiet Q k x) : Origin Q x := by
  have ex : Contact.A Q e x := .inr (fun ⟨k,ek,xk⟩ =>
    silent k (sym _ _ ek) k (.inl rfl) xk)
  rcases contact_reach sym loop run (frame_direction.mp ex) with z|⟨_,_,p,h⟩
  · exact z
  exact (oc_quiet sym (rb_shift_back p) h (silent e loop) e (.inl rfl) loop).elim


/-- To return to the blank, use a common contact d and its
    perpendicular answer c. A change taking c to a contact of f
    supplies both of the intermediate points. -/
theorem cancel_predecessor (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ff : Q f f) (fe : sx_quiet Q f e)
    (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f) (one : ∀ x, ∃ u, TestAt Q f e x u) :
    ∃ n, Contact.A Q e n ∧ sx_quiet Q f n ∧ LocalStep Q e f n o := by
  obtain ⟨_,d,de,df,_⟩ := total o
  obtain ⟨c,dc⟩ := one d
  have ce := (dc.2 f e ff loop fe Eq Eq (repeat_paired.mpr (sc_refl Q)) c f rfl rfl).mpr
    (sym _ _ df)
  have oc : Contact.Agree Q d o c := fun t dt =>
    ⟨fun h => (zero t h).elim,fun h => ((spin_quiet sym).mp dc.1 t dt h).elim⟩
  have eo : Contact.A Q e o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  rcases vis c with fc|⟨_,_,i,p,ci,hit⟩
  · have fo : Contact.A Q f o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
    exact ⟨o,eo,fun t _ => zero t,d,de,df,fun _ _ => Iff.rfl,o,o,c,o,eo,
      fun _ _ => Iff.rfl,fo,fun _ _ => Iff.rfl,ce,fun t ft =>
        ⟨fun h => (zero t h).elim,fun h => ((spin_quiet sym).mp fc t ft h).elim⟩,
      eo,oc,fun _ _ => Iff.rfl⟩
  obtain ⟨b,bf⟩ := p.1.2.1 f
  obtain ⟨n,ne⟩ := p.1.2.1 e
  have en := frame_direction.mpr ((p.1.2.2 ne e).mpr am_unit)
  have fb := frame_direction.mpr ((p.1.2.2 bf f).mpr am_unit)
  have fn' := oc_quiet sym (rb_shift_back p) ne fe
  have nb := hs_pair_same sym p ne bf (rb_shift_meet sym (sym _ _ de) (sym _ _ df))
  have bc := hs_pair_same sym p bf ci (rb_shift_meet sym ff hit)
  have no : Contact.Agree Q f n o := fun t ft =>
    ⟨fun h => ((spin_quiet sym).mp fn' t ft h).elim,fun h => (zero t h).elim⟩
  exact ⟨n,en,fn',d,de,df,no,n,b,c,o,en,fun _ _ => Iff.rfl,fb,
    (frame_directional sym).mpr nb,ce,(frame_directional sym).mpr bc,eo,oc,fun _ _ => Iff.rfl⟩


/-- At a predecessor of the blank every jointly silent point
    is a possible output. Forward comparison with that very same
    input makes all those outputs blank. -/
theorem cancel_hidden (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v)
    (en : Contact.A Q e n) (no : LocalStep Q e f n o)
    (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x := by
  have nx := cancel_replace no
    (fun t et => ⟨fun h => (zero t h).elim,fun h => ((spin_quiet sym).mp ex t et h).elim⟩)
    (fun t ft => ⟨fun h => (zero t h).elim,fun h => ((spin_quiet sym).mp fx t ft h).elim⟩)
  apply cancel_unseen sym loop run
  intro k ke t kt xt
  exact zero t ((m.2 ke en nx no (fun _ _ => Iff.rfl) t kt).mp xt)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCancelMarks
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A normalized perpendicular comparison works in both orders.
    Apply the test at a hypothetical contact on the opposite axis. -/
theorem cancel_reciprocal (sym : ∀ x y, Q x y → Q y x)
    (one : ∀ x, ∃ u, TestAt Q f e x u) (pf : Q p f) (we : Q w e) (pw : sx_quiet Q p w) :
    sx_quiet Q w p := by
  intro t wt pt
  obtain ⟨u,tu⟩ := one t
  have uw := (tu.2 p w pf we pw Eq Eq (repeat_paired.mpr (sc_refl Q)) u p rfl rfl).mpr pt
  exact (spin_quiet sym).mp tu.1 w (local_incidence (frame_direction.mpr (rw_align wt))) uw


/-- A contact between the marks would allow two answers to the
    same blank input. The forward comparison at e separates them. -/
theorem cancel_distinct (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (zero : Origin Q o) (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v) (we : Q w e) (fw : sx_quiet Q f w) :
    ¬ Q f e := by
  intro hit
  have eo : Contact.A Q e o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  have fo : Contact.A Q f o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  have ow : Contact.Agree Q f o w := fun t ft =>
    ⟨fun h => (zero t h).elim,fun h => ((spin_quiet sym).mp fw t ft h).elim⟩
  have ew := (frame_directional sym).mpr (rb_shift_meet sym loop we)
  have oo : LocalStep Q e f o o :=
    ⟨f,hit,ff,fun _ _ => Iff.rfl,o,o,w,o,eo,fun _ _ => Iff.rfl,fo,
      fun _ _ => Iff.rfl,we,ow,eo,ow,fun _ _ => Iff.rfl⟩
  have step : LocalStep Q e f o w := ⟨e,loop,sym _ _ hit,ow,o,o,w,e,eo,fun _ _ => Iff.rfl,
    fo,fun _ _ => Iff.rfl,we,ow,.inl (fun _ => Iff.rfl),ew,fun t et => (ew t et).symm⟩
  exact zero e ((m.2 loop eo step oo (fun _ _ => Iff.rfl) e (.inl rfl)).mp we)


/-- The output of the blank has a paired image meeting e.
    It suffices to use the two projections of this one diagram. -/
theorem cancel_activate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v) (ff : Q f f)
    (one : ∀ x, ∃ u, TestAt Q f e x u)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) :
    ∃ r H G v, LocalStep Q e f o r ∧ sc_pair Q H G ∧ H r v ∧ Q v e ∧ sx_quiet Q f v := by
  obtain ⟨r,h⟩ := m.1 o
  have step := h
  obtain ⟨d,de,df,or',a,b,w,u,ea,oa,fb,ab,we,bw,eu,uw,ru⟩ := h
  have projected {a b : X} (z : Origin Q b) (ea : Contact.A Q e a)
      (oa : Contact.Agree Q e b a) : Origin Q a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,x⟩
    · exact z
    obtain ⟨t,et⟩ := p.2.1.1 e
    exact (z t ((oa t (frame_direction.mpr (p.2.1.aligned et))).mpr
      ((p.2.2 x et).mp loop))).elim
  have za := projected zero ea oa
  have reach := cancel_access sym zero back
  have zb := blank_axis_zero sym reach df fb ((spin_quiet sym).mpr
    (fun t dt bt => za t ((ab t dt).mpr bt)))
  have fw : sx_quiet Q f w := (spin_quiet sym).mpr
    (fun t ft wt => zb t ((bw t ft).mpr wt))
  have fr : sx_quiet Q f r := (spin_quiet sym).mpr
    (fun t ft rt => zero t ((or' t ft).mpr rt))
  rcases lift_split loop (fun _ et => contact_reach sym loop run (frame_direction.mp et))
      (step_project m.1) r with er|⟨t,et,rt⟩
  · have zu := projected (b:=o) zero eu (fun i ei =>
      ⟨fun h => (zero i h).elim,fun h => ((spin_quiet sym).mp er i ei ((ru i ei).mpr h)).elim⟩)
    have dw : sx_quiet Q d w := (spin_quiet sym).mpr fun i di wi => zu i ((uw i di).mpr wi)
    have fd := blank_unique one ff df we fw dw
    exact (cancel_distinct sym loop ff zero m we fw ((fd e).mpr de)).elim
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z r (sym _ _ rt))
  obtain ⟨v,vr⟩ := p.2.1.2.1 r
  have a := rb_shift_back (sc_swap sym p)
  exact ⟨r,_,_,v,step,a,vr,sym _ _ ((p.2.2 h vr).mpr (sym _ _ rt)),oc_quiet sym a vr fr⟩


/-- If a paired image of f meets e then a second application of
    that change yields a point fixed by the unit diagram. -/
theorem cancel_still (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (p : sc_pair Q H G) (ft : H f t) (te : Q t e) :
    ∃ x, H t x ∧ LocalStep Q e f x x := by
  obtain ⟨_,d,de,df,_⟩ := total e
  obtain ⟨a,ea⟩ := p.1.1 e
  obtain ⟨x,tx⟩ := p.1.1 t
  have xa := hs_pair_same sym (rb_shift_back p) tx ea (rb_shift_meet sym te loop)
  have ad := hs_pair_same sym (rb_shift_back p) ea ft
    (rb_shift_meet sym (sym _ _ de) (sym _ _ df))
  have ex := (frame_directional sym).mpr xa
  have at' := (frame_directional sym).mpr ad
  have along := frame_direction.mpr (p.1.aligned ea)
  exact ⟨x,tx,d,de,df,fun _ _ => Iff.rfl,a,t,t,a,along,ex,frame_direction.mpr (p.1.aligned ft),
    at',te,fun _ _ => Iff.rfl,along,at',ex⟩


/-- If f is visible at e, a fixed input and the blank agree at
    v. Forward comparison would make v silent on its own direction.
    The diagonal at this unit contact excludes this. -/
theorem cancel_marks (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v) (ff : Q f f)
    (one : ∀ x, ∃ u, TestAt Q f e x u)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x)
    (column : ∀ x, Q x e → ¬ sx_quiet Q x x) : sx_quiet Q f e := by
  obtain ⟨r,_,_,v,step,a,rv,ve,fv⟩ := cancel_activate sym loop run zero m ff one back
  have vf := cancel_reciprocal sym one ff ve fv
  intro t ft et
  apply cancel_access sym zero back
    t (frame_direction.mpr (rw_align ft)) (fun z => z e (sym _ _ et))
  rintro ⟨_,_,p,h⟩
  obtain ⟨x,tx,xx⟩ := cancel_still sym loop m.1 p h (sym _ _ et)
  have vx := oc_quiet sym p tx (oc_quiet sym p h vf)
  have xr := m.2 ve (.inr (fun ⟨i,_,oi⟩ => zero i oi)) xx step (fun i vi =>
    ⟨fun q => (vx i vi q).elim,fun q => (zero i q).elim⟩)
  have vr : sx_quiet Q v r := fun i vi ri => vx i vi ((xr i vi).mpr ri)
  exact column v ve (oc_quiet sym a rv vr)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCancelTransverse
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Every f-silent point meeting e is an output at the blank.
    Consequently it agrees with e on all rows contacting e. -/
theorem cancel_peak_test (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v) (fe : sx_quiet Q f e)
    (xe : Q x e) (fx : sx_quiet Q f x) (ke : Q k e) : Same Q k x e := by
  have oe := step_unit loop zero sym m.1 fe
  have ox := cancel_replace oe ((frame_directional sym).mpr (rb_shift_meet sym loop xe))
    ((frame_directional sym).mpr (fun i fi =>
      ⟨fun q => (fe i fi q).elim,fun q => (fx i fi q).elim⟩))
  exact m.2 ke (.inr (fun ⟨i,_,oi⟩ => zero i oi)) ox oe (fun _ _ => Iff.rfl)


/-- A point silent at e and contacting f must give the same
    answers as f. This uses only one-sided comparisons at e. -/
theorem cancel_normal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v) (ff : Q f f) (fe : sx_quiet Q f e)
    (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f)
    (one : ∀ x, ∃ u, TestAt Q f e x u) (ep : sx_quiet Q e p) (pf : Q p f) :
    Contact.Row Q p f := by
  apply blank_unique one pf ff loop _ fe
  intro t pt et
  have along := rw_align pt
  rcases vis t with ft|⟨_,_,i,a,ti,hit⟩
  · have apart : ¬ ∃ s, Q p s ∧ Q t s := by
      rcases frame_direction.mpr along with row|miss
      · exact (ep e (.inl rfl) ((row e).mp (sym _ _ et))).elim
      exact miss
    have ea : Contact.A Q e p := by
      right
      rintro ⟨s,es,ps⟩
      have same := cancel_peak_test sym loop zero m fe (sym _ _ et) ft (sym _ _ es)
      exact apart ⟨s,ps,(same s (.inl rfl)).mpr es⟩
    obtain ⟨_,_,a,h⟩ := (contact_reach sym loop run (frame_direction.mp ea)).resolve_left
      (fun z => z f pf)
    exact oc_quiet sym a h fe f (.inl rfl) pf
  have pi := (a.1.2.2 ti p).mp along
  have ip := ge_touch pi pf hit
  have ei : sx_quiet Q e i := fun s es hs => ep s es ((ip s).mpr hs)
  exact oc_quiet sym (rb_shift_back a) ti ei e (.inl rfl) (sym _ _ et)


/-- Every nonblank point silent at e comes from f. The other
    alternative of visibility would put it at the common blank. -/
theorem cancel_transverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v) (ff : Q f f) (fe : sx_quiet Q f e)
    (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f)
    (one : ∀ x, ∃ u, TestAt Q f e x u) (hidden : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x) :
    ∀ x, sx_quiet Q e x → Origin Q x ∨ ∃ H G, sc_pair Q H G ∧ H f x := by
  intro x ex
  rcases vis x with fx|⟨_,_,b,p,h,bf⟩
  · exact .inl (hidden x ex fx)
  have row := cancel_normal sym loop run zero m ff fe vis one (oc_quiet sym p h ex) bf
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact .inr ⟨_,_,rb_shift_back q,sat _ _ _ h row⟩


/-- The f reading and all directions contacting e exhaust the
    comparison table. No separation by the two marks is used here. -/
theorem cancel_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (trans : ∀ x, sx_quiet Q e x → Origin Q x ∨ ∃ H G, sc_pair Q H G ∧ H f x)
    (same : Same Q f x y) (all : ∀ k, Q k e → Same Q k x y) :
    Contact.Row Q x y := by
  intro t
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (step_project total) t with et|⟨i,ei,ti⟩
  · rcases trans t et with z|⟨_,_,p,h⟩
    · exact ⟨fun q => (z x (sym _ _ q)).elim,fun q => (z y (sym _ _ q)).elim⟩
    exact rsl_read sym p h same t (.inl rfl)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp ei)).resolve_left
    (fun z => z t (sym _ _ ti))
  obtain ⟨k,kt⟩ := p.2.1.2.1 t
  have ke := sym _ _ ((p.2.2 h kt).mpr (sym _ _ ti))
  exact rsl_read sym (sc_swap sym p) kt (all k ke) t (.inl rfl)


/-- Upgrade the comparison with e to the whole row. -/
theorem cancel_peak (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v) (fe : sx_quiet Q f e)
    (trans : ∀ x, sx_quiet Q e x → Origin Q x ∨ ∃ H G, sc_pair Q H G ∧ H f x) :
    ∀ x, Q x e → sx_quiet Q f x → Contact.Row Q x e := by
  intro x xe fx
  exact cancel_read sym loop run m.1 trans
    (fun t ft => ⟨fun q => (fx t ft q).elim,fun q => (fe t ft q).elim⟩)
    (fun _ => cancel_peak_test sym loop zero m fe xe fx)


/-- The silent references are precisely the tests in (4) at e.
    This implication precedes separation by the two directions. -/
theorem cancel_direction (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (hidden : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x)
    (peak : ∀ x, Q x e → sx_quiet Q f x → Contact.Row Q x e)
    (fx : sx_quiet Q f x) : Contact.A Q e x := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (step_project total) x with ex|⟨t,et,xt⟩
  · exact .inr (fun ⟨i,_,xi⟩ => hidden x ex fx i xi)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z x (sym _ _ xt))
  obtain ⟨b,bx⟩ := p.2.1.2.1 x
  have be := sym _ _ ((p.2.2 h bx).mpr (sym _ _ xt))
  have fb := oc_quiet sym (rb_shift_back (sc_swap sym p)) bx fx
  have row := peak b be fb
  exact frame_direction.mpr ((p.2.1.2.2 bx e).mp (am_along am_unit (am_rev row)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCancelRank
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Every e-silent point has an f-silent representative on any
    direction meeting the unit. -/
theorem cancel_reference (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (fe : sx_quiet Q f e)
    (peak : ∀ x, Q x e → sx_quiet Q f x → Contact.Row Q x e)
    (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f)
    (trans : ∀ x, sx_quiet Q e x → Origin Q x ∨ ∃ H G, sc_pair Q H G ∧ H f x) (ke : Q k e)
    (ex : sx_quiet Q e x) : ∃ a, sx_quiet Q f a ∧ Same Q k x a := by
  have fo : sx_quiet Q f o := fun t _ => zero t
  rcases trans _ ex with z|⟨_,_,r,h⟩
  · exact ⟨o,fo,fun t _ => ⟨fun a => (z t a).elim,fun a => (zero t a).elim⟩⟩
  rcases vis k with fk|⟨_,_,i,p,ki,hit⟩
  · have row := peak k ke fk
    refine ⟨o,fo,?_⟩
    intro t kt
    have et := frame_direction.mpr (total_aligned_flip
      (am_along (total_aligned_flip (rw_align kt)) row))
    exact ⟨fun a => ((spin_quiet sym).mp ex t et a).elim,fun a => (zero t a).elim⟩
  obtain ⟨t,tf⟩ := p.2.1.2.1 f
  have tk := sym _ _ ((p.2.2 ki tf).mpr hit)
  have q := sc_join (sc_swap sym p) r
  obtain ⟨a,ea⟩ := q.1.1 e
  exact ⟨a,oc_quiet sym q ea fe,hs_pair_same sym (rb_shift_back q)
    ⟨f,tf,h⟩ ea (rb_shift_meet sym tk (sym _ _ ke))⟩


/-- A step from a point silent at e can reach every point with
    the same second reading and the prescribed unit contact. -/
theorem cancel_land (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (fe : sx_quiet Q f e)
    (eb : sx_quiet Q e b) (xe : Q x e) (bx : Same Q f b x) :
    LocalStep Q e f b x := by
  obtain ⟨_,d,de,df,_⟩ := total o
  have eo : Contact.A Q e o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  have fo : Contact.A Q f o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  exact ⟨d,de,df,(frame_directional sym).mpr bx,o,o,e,e,eo,
    (frame_directional sym).mpr (fun t et =>
      ⟨fun h => (eb t et h).elim,fun h => (zero t h).elim⟩),
    fo,fun _ _ => Iff.rfl,loop,(frame_directional sym).mpr (fun t ft =>
      ⟨fun h => (zero t h).elim,fun h => (fe t ft h).elim⟩),
    .inl (fun _ => Iff.rfl),fun _ _ => Iff.rfl,
    (frame_directional sym).mpr (rb_shift_meet sym xe loop)⟩


/-- At the unit column a single source b produces both candidates.
    Compare each to the same output of a silent representative. -/
theorem cancel_column (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (peak : ∀ x, Q x e → sx_quiet Q f x → Contact.Row Q x e)
    (m : StepForward Q e f (LocalStep Q e f)) (ff : Q f f) (fe : sx_quiet Q f e)
    (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f)
    (trans : ∀ x, sx_quiet Q e x → Origin Q x ∨ ∃ H G, sc_pair Q H G ∧ H f x)
    (xe : Q x e) (ye : Q y e) (xy : Same Q f x y) : Contact.Row Q x y := by
  obtain ⟨b,eb,xb⟩ := step_other sym loop run zero ff fe vis x
  have bx := cancel_land sym loop zero m.1 fe eb xe (fun t ft => (xb t ft).symm)
  have by' := cancel_land sym loop zero m.1 fe eb ye
    (fun t ft => (xb t ft).symm.trans (xy t ft))
  apply cancel_read sym loop run m.1 trans xy
  intro k ke
  obtain ⟨a,fa,ba⟩ := cancel_reference sym zero fe peak vis trans ke eb
  obtain ⟨v,av⟩ := m.1 a
  exact fun t kt =>
    (m.2.1 ke fa bx av ba t kt).trans (m.2.1 ke fa by' av ba t kt).symm


/-- For equal silent first readings, use the transverse classification.
    Otherwise move the shared contact to the unit column. -/
theorem cancel_rank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (peak : ∀ x, Q x e → sx_quiet Q f x → Contact.Row Q x e)
    (m : StepForward Q e f (LocalStep Q e f)) (ff : Q f f) (fe : sx_quiet Q f e)
    (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f)
    (trans : ∀ x, sx_quiet Q e x → Origin Q x ∨ ∃ H G, sc_pair Q H G ∧ H f x) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  intro x y ex fx
  have same := (frame_directional sym).mp fx
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (step_project m.1) x with miss|⟨t,et,xt⟩
  · have ey : sx_quiet Q e y := fun t et yt =>
      miss t et ((frame_directional sym).mp ex t et |>.mpr yt)
    apply cancel_read sym loop run m.1 trans same
    intro k ke
    rcases trans x miss with zx|⟨_,_,p,h⟩
    · rcases trans y ey with zy|⟨_,_,p,h⟩
      · exact fun t _ => ⟨fun a => (zx t a).elim,fun a => (zy t a).elim⟩
      obtain ⟨j,fj⟩ := p.2.1.1 f
      exact (zx j ((fx j (frame_direction.mpr (p.2.1.aligned fj))).mpr
        ((p.2.2 h fj).mp ff))).elim
    obtain ⟨j,fj⟩ := p.2.1.1 f
    have xj := (p.2.2 h fj).mp ff
    have yj := (fx j (frame_direction.mpr (p.2.1.aligned fj))).mp xj
    rcases trans y ey with zy|⟨_,_,q,g⟩
    · exact (zy j yj).elim
    have along := (p.1.2.2 h y).mp (total_aligned_flip (q.1.aligned g))
    exact fun t _ => ge_touch (total_aligned_flip along) xj yj t
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z x (sym _ _ xt))
  obtain ⟨a,ax⟩ := p.2.1.2.1 x
  obtain ⟨b,by'⟩ := p.2.1.2.1 y
  have ae := sym _ _ ((p.2.2 h ax).mpr (sym _ _ xt))
  have be := sym _ _ ((p.2.2 h by').mpr (sym _ _ ((ex t et).mp xt)))
  have q := sc_swap sym p
  have ab := cancel_column sym loop run zero peak m ff fe vis trans ae be
    (hs_pair_same sym q ax by' same)
  exact rw_pair_congr q ax by' ab

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCancelInverse
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

theorem cancel_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) (fe : sx_quiet Q f e) :
    sx_quiet Q f x ↔ Contact.A Q e x := by
  have all (a : X) (ea : Contact.A Q e a) : sx_quiet Q f a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
    · exact fun t _ => z t
    exact oc_quiet sym p h fe
  refine ⟨?_,all x⟩
  intro miss
  obtain ⟨a,ea,xa⟩ := step_project total x
  have same : Same Q f a x := fun t ft =>
    ⟨fun h => (all a ea t ft h).elim,fun h => (miss t ft h).elim⟩
  have row := both a x (fun t et => (xa t et).symm) ((frame_directional sym).mpr same)
  exact frame_direction.mpr (am_along (frame_direction.mp ea) row)


/-- Conjugate the unit step to send e to the blank. The returning
    change has exactly the same one-sided comparison property. -/
theorem cancel_reverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : StepForward Q e f (LocalStep Q e f)) (fe : sx_quiet Q f e)
    (en : Contact.A Q e n) (no : LocalStep Q e f n o) :
    ∃ N, StepForward Q e f N ∧ N e o := by
  have oe := step_unit loop zero sym m.1 fe
  rcases contact_reach sym loop run (frame_direction.mp en) with z|⟨_,_,p,h⟩
  · have ne := m.2.1 loop (fun t _ => zero t) no oe
      (fun i _ => ⟨fun q => (z i q).elim,fun q => (zero i q).elim⟩)
    exact (zero e ((ne e (.inl rfl)).mpr loop)).elim
  obtain ⟨_,q,ne,oo⟩ := lift_keep_blank zero (rb_shift_back p) h
  exact ⟨_,step_conjugate sym m q,n,o,ne,no,oo⟩


theorem cancel_then (m : StepForward Q e f M) (n : StepForward Q e f N) :
    StepForward Q e f (fun x z => ∃ y, M x y ∧ N y z) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨y,h⟩ := m.1 x
    obtain ⟨z,g⟩ := n.1 y
    exact ⟨z,y,h,g⟩
  · rintro k x a u v ke fa ⟨y,xy,yu⟩ ⟨b,ab,bv⟩ xa
    exact n.2.1 ke (step_silent m ab fa) yu bv (m.2.1 ke fa xy ab xa)
  rintro x y ⟨z,xz,zy⟩ t ft
  exact (m.2.2 xz t ft).trans (n.2.2 zy t ft)


/-- If a change fixes the blank, it fixes every point on the other
    axis. Only comparisons at e and the unchanged f reading are used. -/
theorem cancel_fix_other (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) (axis : ∀ x, sx_quiet Q f x ↔ Contact.A Q e x)
    (m : StepForward Q e f M) (oo : M o o) (fb : Contact.A Q f b) (br : M b r) :
    Contact.Row Q b r := by
  have eb : sx_quiet Q e b := fun t et bt =>
    (spin_quiet sym).mp ((axis t).mpr (frame_direction.mpr (rw_align et))) b fb (sym _ _ bt)
  have bo : Same Q e b o := fun t et =>
    ⟨fun q => (eb t et q).elim,fun q => (zero t q).elim⟩
  have ro := m.2.1 loop (fun t _ => zero t) br oo bo
  exact both b r ((frame_directional sym).mpr fun t et => (bo t et).trans (ro t et).symm)
    ((frame_directional sym).mpr (m.2.2 br))


/-- A change fixing the blank fixes the entire table. The existing
    unit diagram gives a comparison with the transverse point b
    at the contact d. It determines the row of the first projection. -/
theorem cancel_identity (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (axis : ∀ x, sx_quiet Q f x ↔ Contact.A Q e x) (m : StepForward Q e f M)
    (oo : M o o) (xy : M x y) : Contact.Row Q x y := by
  obtain ⟨_,d,de,_,_,a,b,_,_,ea,xa,fb,ab,_⟩ := total x
  obtain ⟨c,ac⟩ := m.1 a
  obtain ⟨r,br⟩ := m.1 b
  have fixed := cancel_fix_other sym loop zero both axis m oo fb br
  have fa := (axis a).mpr ea
  have ec := (axis c).mp (step_silent m ac fa)
  have ba : Same Q d b a := (frame_directional sym).mp (fun t dt => (ab t dt).symm)
  have rc := m.2.1 de fa br ac ba
  have same : Same Q d a c := fun t dt =>
    (ba t dt).symm.trans ((fixed t).trans (rc t dt))
  have row := early_conj_line sym loop run (sym _ _ de)
    (frame_direction.mp ea) (frame_direction.mp ec) same
  have yc := (frame_directional sym).mpr (m.2.1 loop fa xy ac ((frame_directional sym).mp xa))
  exact both x y (fun t et => (xa t et).trans ((row t).trans (yc t et).symm))
    ((frame_directional sym).mpr (m.2.2 xy))


/-- The step followed by the returning change fixes the blank,
    so it is a left inverse on rows. -/
theorem cancel_left (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : StepForward Q e f (LocalStep Q e f)) (fe : sx_quiet Q f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) (en : Contact.A Q e n) (no : LocalStep Q e f n o) :
    ∃ N, StepForward Q e f N ∧ N e o ∧
      ∀ x y z, LocalStep Q e f x y → N y z → Contact.Row Q x z := by
  obtain ⟨N,g,eo⟩ := cancel_reverse sym loop run zero m fe en no
  have h := cancel_then m g
  have oe := step_unit loop zero sym m.1 fe
  exact ⟨N,g,eo,fun _ y _ xy yz => cancel_identity sym loop run zero m.1 both
    (fun _ => cancel_axis sym loop run m.1 both fe) h ⟨e,oe,eo⟩ ⟨y,xy,yz⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCancelReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Local readings suffice for the forward law. -/
theorem cancel_local (sym : ∀ x y, Q x y → Q y x)
    (ax : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v := by
  intro k x a u v ke ea xu av h
  exact (frame_directional sym).mp (ax k x a u v ke ea ((frame_directional sym).mpr h) xu av)


/-- The shared-answer criterion now follows from the computed left inverse. -/
theorem cancel_alias (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (one : ∀ x, ∃ y, N x y) (left : ∀ x y z, LocalStep Q e f x y → N y z → Contact.Row Q x z) :
    ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u := by
  intro x y
  constructor
  · intro row
    obtain ⟨u,xu⟩ := total x
    exact ⟨u,xu,step_input (fun t _ => row t) (fun t _ => row t) xu⟩
  rintro ⟨u,xu,yu⟩
  obtain ⟨z,uz⟩ := one u
  exact fun t => (left x u z xu uz t).trans (left y u z yu uz t).symm


/-- Derive separation, the left inverse and the complete two-way
    comparison rule, before constructing a turn, coordinates or a kernel. -/
theorem cancel_recover (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (ax : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TestAt Q f e x u)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (column : ∀ x, Q x e → ¬ sx_quiet Q x x) :
    sx_quiet Q f e ∧ (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
    (∃ N, StepForward Q e f N ∧ N e o ∧
      ∀ x y z, LocalStep Q e f x y → N y z → Contact.Row Q x z) ∧ (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧ (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) := by
  have small : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v := ⟨total,cancel_local sym ax⟩
  have fe := cancel_marks sym loop run zero small ff one back column
  have vis := cancel_visible sym loop run zero total ff fe one back
  obtain ⟨n,en,_,no⟩ := cancel_predecessor sym loop zero total ff fe vis one
  have hidden : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x :=
    fun _ => cancel_hidden sym loop run zero small en no
  have trans := cancel_transverse sym loop run zero small ff fe vis one hidden
  have peak := cancel_peak sym loop run zero small fe trans
  have m := cancel_forward sym total (fun k x a u v ke fa =>
    ax k x a u v ke (cancel_direction sym loop run total hidden peak fa))
  have both := cancel_rank sym loop run zero peak m ff fe vis trans
  obtain ⟨N,g,eo,left⟩ := cancel_left sym loop run zero m fe both en no
  have rows := cancel_alias total g.1 left
  have proxy := step_proxy sym loop run zero rows fe vis ff m
  have direct : ∀ {k x y u v}, Q k e → LocalStep Q e f x u → LocalStep Q e f y v →
      (Same Q k x y ↔ Same Q k u v) := step_reflect sym loop run rows fe m proxy
  refine ⟨fe,both,⟨N,g,eo,left⟩,rows,lift_equality.mpr ⟨m.1,?_⟩⟩
  intro k x y u v xu yv
  have eq := step_all (k:=k) sym loop run rows ff fe vis m direct xu yv
  exact (frame_directional sym).trans (eq.trans (frame_directional sym).symm)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHStepFixed
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- For fixed geometric tests the entire remaining condition is
    exact return of the point relation. The geometric tests
    themselves already supply a blank. -/
theorem step_frontier (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) :
    (∃ K L, rax_solution Q e K L) ↔ (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) := by
  have prior := step_equivalence.mpr geo
  obtain ⟨sym,loop,roots,f,_,rows,_,flow⟩ := geo
  obtain ⟨_,o,zero⟩ := step_start sym loop roots (step_total rows) ((blank_flow sym).mpr flow)
  refine ⟨fun sol => (step_fixed zero).mpr
    (self_point (contact_direction_iff.mpr ⟨loop,sol⟩)),?_⟩
  intro fixed
  have point := (step_fixed zero).mp fixed
  exact (blank_column.mpr ⟨prior,o,zero,
    fun k _ => (blank_switch zero).mp point k⟩).2


theorem step_fixed_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) := by
  constructor
  · intro sol
    have geo := step_equivalence.mp (blank_column.mp sol).1
    exact ⟨geo,(step_frontier geo).mp sol.2⟩
  rintro ⟨geo,fixed⟩
  exact ⟨geo.2.1,(step_frontier geo).mpr fixed⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCancelColumn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The only use of point recognition in the forward argument is
    to exclude a blank self-comparison at a unit contact. -/
theorem cancel_diagonal (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) : ∀ x, Q x e → ¬ sx_quiet Q x x := by
  intro v ve silent
  have vv := (spin_quiet sym).mp silent
  have ov := (point v o).mpr ⟨.inr (fun ⟨i,_,oi⟩ => zero i oi),fun i vi =>
    ⟨fun q => (zero i q).elim,fun q => (vv i vi q).elim⟩⟩
  exact zero e ((ov e).mpr ve)


theorem cancel_blank (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) : ∃ o, Origin Q o := by
  obtain ⟨sym,loop,roots,_,ff,total,_,one,back⟩ := geo
  exact (cancel_start sym loop ff roots total one back).2


/-- Global blank reflection is a consequence of the recovered motion. -/
theorem cancel_global (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (ff : Q f f) (fe : sx_quiet Q f e)
    (one : ∀ x, ∃ u, TestAt Q f e x u)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) : ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x := by
  have turn : ∀ x, ∃ u, TurnAt Q f e x u := fun x =>
    (one x).imp (fun _ a => cancel_turn sym loop ff fe zero back a)
  have rot := (spin_canonical sym loop run ff fe eq turn).1
  exact fun x => ⟨one x,fun _ xu => (rot.1.origin
    (cancel_turn sym loop ff fe zero back xu)).mpr⟩


/-- Recover each of the old input tests at the very same marks. -/
theorem cancel_expand (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x)
    (column : ∀ x, Q x e → ¬ sx_quiet Q x x) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x := by
  obtain ⟨sym,loop,roots,f,ff,total,ax,one,back⟩ := geo
  obtain ⟨run,o,zero⟩ := cancel_start sym loop ff roots total one back
  obtain ⟨fe,_,_,rows,eq⟩ := cancel_recover sym loop ff total ax one back run zero column
  have flow := cancel_global sym loop run zero ff fe one back eq
  exact ⟨sym,loop,roots,f,ff,rows,(step_restrict eq).2,flow⟩


/-- Restricting the old tests uses no point law. -/
theorem cancel_restrict (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x := by
  obtain ⟨sym,loop,roots,f,ff,rows,ax,flow⟩ := geo
  have eq := (step_restore sym loop ff roots rows ax ((blank_flow sym).mpr flow)).2
  refine ⟨sym,loop,roots,f,ff,step_total rows,?_,fun x => (flow x).1,
    fun x u _ => (flow x).2 u⟩
  intro k x a u v _ _ h xu av
  exact ((lift_equality.mp eq).2 k x a u v xu av).mp h


theorem cancel_from_box (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x := by
  obtain ⟨_,zero⟩ := cancel_blank geo
  exact cancel_expand geo (cancel_diagonal geo.1 zero point)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCancelCriterion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

theorem cancel_fixed (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k :=
  step_rows_fixed (R:=Q) (fun x k => (point k x).symm)


/-- The point rule and the remaining local tests are displayed separately. -/
theorem cancel_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x := by
  constructor
  · intro sol
    exact ⟨self_point (contact_direction_iff.mpr sol),
      cancel_restrict (step_fixed_criterion.mp sol).1⟩
  rintro ⟨point,geo⟩
  exact step_fixed_criterion.mpr ⟨cancel_from_box geo point,cancel_fixed point⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCancelSelection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Changing the presentation of either graph entry by entry preserves
    the solution. The proof needs no equality of functions. -/
theorem cancel_graph {C B : X → X → X → Prop} (s : rax_solution Q e C B)
    (first : ∀ x y a, K x y a ↔ C x y a) (second : ∀ x y b, L x y b ↔ B x y b) :
    rax_solution Q e K L := by
  obtain ⟨o,f,M,D,P,w,c,b⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,
    fun x y a => (first x y a).trans (c x y a),fun x y a => (second x y a).trans (b x y a)⟩)


/-- Eliminate the frame, the second mark, and the selected blank
    from the expression for the two graphs. The same S appears in
    opposite slots. Even the name of the pole is quantified locally. -/
theorem cancel_equation (s : rax_solution Q e K L) (loop : Q e e) :
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, IntrinsicSum Q e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    (∀ x y a, K x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
    (∀ x y b, L x y b ↔ ∃ z t o, RawRead Q e y x z ∧ Origin Q o ∧
      IntrinsicSum Q z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))) := by
  intro mul S
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have zero := ra_origin w
  have tests := contact_directions s loop
  obtain ⟨kc,lp⟩ := local_faces w loop tests.2.2.1 k l
  have prod (a x y : X) : am_mul Q e o a x y ↔ mul a x y :=
    contact_multiply tests zero a x y
  have action (z b a : X) :
      (∃ r, ac_shift Q e o z r ∧ am_mul Q e o r b a) ↔ S z b a := by
    constructor
    · rintro ⟨r,⟨c,d,h,p,q⟩,m⟩
      exact ⟨c,d,r,h,(prod _ _ _).mp p,(prod _ _ _).mp q,(prod _ _ _).mp m⟩
    rintro ⟨c,d,r,h,p,q,m⟩
    exact ⟨r,⟨c,d,h,(prod _ _ _).mpr p,(prod _ _ _).mpr q⟩,(prod _ _ _).mpr m⟩
  have blank {i : X} (zi : Origin Q i) : SameRow Q i o :=
    fun t => ⟨fun q => (zi t q).elim,fun q => (zero t q).elim⟩
  constructor
  · intro x y a
    exact (kc x y a).trans (exists_congr (fun z => and_congr Iff.rfl (action z e a)))
  intro x y b
  apply (lp x y b).trans
  constructor
  · rintro ⟨z,t,read,neg,h|⟨h,bo⟩⟩
    · exact ⟨z,t,o,read,zero,neg,.inl ((action _ _ _).mp h)⟩
    exact ⟨z,t,o,read,zero,neg,.inr ⟨(action _ _ _).mp h,fun i q => zero i ((bo i).mp q)⟩⟩
  rintro ⟨z,t,i,read,zi,neg,h⟩
  refine ⟨z,t,read,(ag_rows w am_refl am_refl (blank zi)).mp neg,?_⟩
  rcases h with h|⟨h,zb⟩
  · exact .inl ((action _ _ _).mpr h)
  obtain ⟨r,p,m⟩ := (action _ _ _).mpr h
  exact .inr ⟨⟨r,p,am_move w m am_refl am_refl (blank zi)⟩,blank zb⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCancelDatum
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The point rule holds in both presentations, regardless of the
    sign of the original unit contact. -/
theorem cancel_point (s : rax_solution Q e K L) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  have pos := (hs_both_inputs s).2
  have point := (cancel_criterion.mp ⟨(hs_face_order s).2,K,L,pos⟩).1
  obtain ⟨a,b⟩ := calibration_inputs s
  obtain ⟨c,d⟩ := calibration_inputs pos
  intro k x
  have reads (i : X) := (b i x k).trans (d i x k).symm
  have rows : Contact.Row Q x k ↔ Contact.Row (Links L) x k :=
    (Contact.whole Q x k).trans ((Iff.intro
      (fun r i => (reads i).mp (r i)) (fun r i => (reads i).mpr (r i))).trans
      (Contact.whole (Links L) x k).symm)
  exact rows.trans ((point k x).trans
    (and_congr ((c k x).trans (a k x).symm) (reads k).symm))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHActUnit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- All normalized placements can be read before choosing a unit.
    The two alternatives allow either presentation of the contact table. -/
theorem act_unit (s : rax_solution Q e K L) (zero : Origin Q o) :
    (∃ U V, rax_solution Q i U V) ↔ Q i i ∨ ∃ n, IntrinsicSum Q i n o ∧ Q n i := by
  obtain ⟨p,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have op := (am_is_zero w).mp zero
  apply Iff.trans (un_support.symm.trans ((un_mark_norm w).trans (un_level w)))
  exact or_congr Iff.rfl (exists_congr fun _ =>
    and_congr (ag_rows w am_refl am_refl (am_rev op)) Iff.rfl)


/-- On the contact presentation with a loop at the mark,
    the admissible marks are exactly the diagonal contacts. -/
theorem act_loop (s : rax_solution Q e K L) (loop : Q e e) :
    (∃ U V, rax_solution Q i U V) ↔ Q i i := by
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact un_support.symm.trans ((un_mark_norm w).trans
    ⟨fun h => (ap_contact h).mpr loop,fun hit => (un_level w).mpr (.inl hit)⟩)


/-- A single motion can move to any other unit and preserve both
    input comparisons with their original values held fixed. -/
theorem act_orbit (s : rax_solution Q e K L) :
    (∃ U V, rax_solution Q i U V) ↔ ∃ R, Bridge Q Q R ∧ TableAction K R ∧ TableAction L R ∧ R e i := by
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  constructor
  · intro atI
    have ii := (un_mark_norm w).mp (un_support.mpr atI)
    obtain ⟨R,g,h,ei⟩ := (shell_orbit w k l (ap_scalar w am_unit) (y:=i)).2.1.mp ii
    refine ⟨R,⟨g.total,g.onto,?_⟩,g,h,ei⟩
    intro x y u v xu yv
    obtain ⟨_,a,_⟩ := ap_total w x y
    exact (ap_contact a).trans (ap_contact ((hs_action_linear w k l g).1 xu yv a)).symm
  rintro ⟨_,_,g,_,ei⟩
  exact un_support.mp ((un_mark_norm w).mpr
    ((hs_action_linear w k l g).1 ei ei (ap_scalar w am_unit)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHActTransport
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- Transport the coefficient label alone while keeping both
    arguments literally unchanged. -/
theorem act_labels (s : rax_solution Q e K L) (t : rax_solution Q i U V)
    (d : Bridge Q Q R) (ei : R e i) (g : TableAction K R) :
    ∀ x y a c, R a c → (K x y a ↔ U x y c) ∧ (L x y a ↔ V x y c) := by
  obtain ⟨o,f,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨b,ob⟩ := d.left o
  obtain ⟨j,fj⟩ := d.left f
  have base : rax_solution Q i (ac_compact Q i b) (ac_partner Q i b) :=
    rax_solution_iff.mpr (au_build (rw_across d ei ob fj w))
  obtain ⟨u,v⟩ := rax_same_mark base t
  have h := (hs_same_group s R).2.mp g
  intro x y a c ac
  obtain ⟨p,px⟩ := d.right x
  obtain ⟨q,qy⟩ := d.right y
  exact ⟨(g.compares px qy a).symm.trans ((k p q a).trans
    ((un_compact d ei ob px qy ac).trans (u x y c))),
    (h.compares px qy a).symm.trans ((l p q a).trans
    ((un_partner d ei ob px qy ac).trans (v x y c)))⟩


/-- The same transport preserves scalar application at every
    argument. Neither the vector p nor the answer z moves. -/
theorem act_multiplier (s : rax_solution Q e K L) (d : Bridge Q Q R) (ei : R e i) (g : TableAction K R)
    (zero : Origin Q o) (blank : Origin Q b) :
    ∀ a c p z, R a c → (am_mul Q e o a p z ↔ am_mul Q i b c p z) := by
  obtain ⟨u,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨v,uv⟩ := d.left u
  have ou := (am_is_zero w).mp zero
  have vu := (am_is_zero w).mp ((d.origin uv).mp (ra_origin w))
  have vb := am_trans vu (am_rev ((am_is_zero w).mp blank))
  intro a c p z ac
  obtain ⟨x,xp⟩ := d.right p
  obtain ⟨y,yz⟩ := d.right z
  have same : am_mul Q e u a p z ↔ am_mul Q e u a x y :=
    ⟨(hs_action_linear w k l (hs_action_reverse g)).2.2.2
        (show Reverse R p x from xp) (show Reverse R z y from yz),
      (hs_action_linear w k l g).2.2.2 xp yz⟩
  have moved := same.trans (un_mul d ei uv ac xp yz)
  exact ⟨fun m => hs_rebase_mul w am_refl vb am_refl
      (moved.mp (hs_rebase_mul w am_refl ou am_refl m)),
    fun m => hs_rebase_mul w am_refl (am_rev ou) am_refl
      (moved.mpr (hs_rebase_mul w am_refl (am_rev vb) am_refl m))⟩


/-- For any two solutions there is a common transformation of
    the scalar labels of both faces. Each transformed scalar
    has exactly the same action on the original points. -/
theorem act_transport (s : rax_solution Q e K L) (t : rax_solution Q i U V)
    (zero : Origin Q o) (blank : Origin Q b) :
    ∃ R, Bridge Q Q R ∧ TableAction K R ∧ TableAction L R ∧ R e i ∧
      (∀ x y a c, R a c → (K x y a ↔ U x y c) ∧ (L x y a ↔ V x y c)) ∧
      ∀ a c p z, R a c → (am_mul Q e o a p z ↔ am_mul Q i b c p z) := by
  obtain ⟨R,d,g,h,ei⟩ := (act_orbit s).mp ⟨U,V,t⟩
  exact ⟨R,d,g,h,ei,act_labels s t d ei g,act_multiplier s d ei g zero blank⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHActCell
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- The response of one evaluated cell to a point. Each witness
    supplies a blank, a unit detected by contact, and a coefficient.
    All three witnesses are bound. -/
def CellAction (Q : X → X → Prop) (F : X → X → X → X → Prop) (x y p z : X) :=
  ∃ o i a, Origin Q o ∧ (Q i i ∨ ∃ n, IntrinsicSum Q i n o ∧ Q n i) ∧
    F i x y a ∧ am_mul Q i o a p z


/-- The two actions agree on the original arguments and responses
    without a change of labels in any of the four slots. -/
theorem act_independent (s : rax_solution Q e K L) (t : rax_solution Q i U V)
    (zero : Origin Q o) (blank : Origin Q b) :
    ∀ x y p z,
      ((∃ a, K x y a ∧ am_mul Q e o a p z) ↔ ∃ c, U x y c ∧ am_mul Q i b c p z) ∧
      ((∃ a, L x y a ∧ am_mul Q e o a p z) ↔ ∃ c, V x y c ∧ am_mul Q i b c p z) := by
  obtain ⟨R,d,_,_,_,cells,mul⟩ := act_transport s t zero blank
  intro x y p z
  constructor
  · constructor
    · rintro ⟨a,h,m⟩
      obtain ⟨c,ac⟩ := d.left a
      exact ⟨c,((cells x y a c ac).1).mp h,(mul a c p z ac).mp m⟩
    rintro ⟨c,h,m⟩
    obtain ⟨a,ac⟩ := d.right c
    exact ⟨a,((cells x y a c ac).1).mpr h,(mul a c p z ac).mpr m⟩
  constructor
  · rintro ⟨a,h,m⟩
    obtain ⟨c,ac⟩ := d.left a
    exact ⟨c,((cells x y a c ac).2).mp h,(mul a c p z ac).mp m⟩
  rintro ⟨c,h,m⟩
  obtain ⟨a,ac⟩ := d.right c
  exact ⟨a,((cells x y a c ac).2).mpr h,(mul a c p z ac).mpr m⟩


/-- One solution suffices to evaluate the action obtained by
    ranging over all candidate units and all blank names. -/
theorem act_cell (s : rax_solution Q e K L) (zero : Origin Q o) :
    ∀ x y p z,
    (CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ ∃ a, K x y a ∧ am_mul Q e o a p z) ∧
    (CellAction Q (CalSecond (Contact.Agree Q)) x y p z ↔ ∃ a, L x y a ∧ am_mul Q e o a p z) := by
  have here := (act_unit (i:=e) s zero).mp ⟨K,L,s⟩
  obtain ⟨first,second⟩ := calibration_return s (E:=Contact.Agree Q) (i:=e)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  intro x y p z
  constructor
  · constructor
    · rintro ⟨b,i,c,blank,hit,h,m⟩
      obtain ⟨U,V,t⟩ := (act_unit s blank).mpr hit
      have read := calibration_return t (E:=Contact.Agree Q) (i:=i)
        (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
      exact (act_independent s t zero blank x y p z).1.mpr ⟨c,(read.1 x y c).mp h,m⟩
    rintro ⟨a,h,m⟩
    exact ⟨o,e,a,zero,here,(first x y a).mpr h,m⟩
  constructor
  · rintro ⟨b,i,c,blank,hit,h,m⟩
    obtain ⟨U,V,t⟩ := (act_unit s blank).mpr hit
    have read := calibration_return t (E:=Contact.Agree Q) (i:=i)
      (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    exact (act_independent s t zero blank x y p z).2.mpr ⟨c,(read.2 x y c).mp h,m⟩
  rintro ⟨a,h,m⟩
  exact ⟨o,e,a,zero,here,(second x y a).mpr h,m⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHActRecover
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- Uniqueness of a coefficient up to rows suffices to compute
    the whole response using any one of its names. -/
theorem act_apply (w : rw_marked Q e o f M D P)
    (one : ∀ x y a b, K x y a → K x y b → SameRow Q a b) (ka : K x y a) :
    (∃ c, K x y c ∧ am_mul Q e o c p z) ↔ am_mul Q e o a p z := by
  refine ⟨?_,fun m => ⟨a,ka,m⟩⟩
  rintro ⟨c,kc,m⟩
  exact am_move w m (one x y c a kc ka) am_refl am_refl


/-- Evaluation at the unit recovers both original graphs exactly. -/
theorem act_read (s : rax_solution Q e K L) :
    ∀ x y a, (CellAction Q (CalFirst (Contact.Agree Q)) x y e a ↔ K x y a) ∧
    (CellAction Q (CalSecond (Contact.Agree Q)) x y e a ↔ L x y a) := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  intro x y a
  obtain ⟨first,second⟩ := act_cell s (ra_origin w) x y e a
  constructor
  · apply first.trans
    refine ⟨?_,fun ka => ⟨a,ka,am_one_right w ((compact_entries w k).1 x y a ka)⟩⟩
    rintro ⟨c,kc,m⟩
    have ca := am_congr w (am_one_right w (ad_axis w m)) m am_refl am_refl
    exact (k x y a).mpr ((ac_move w am_refl am_refl ca).1 ((k x y c).mp kc))
  apply second.trans
  refine ⟨?_,fun la => ⟨a,la,am_one_right w ((partner_entries w l).1 x y a la)⟩⟩
  rintro ⟨d,ld,m⟩
  have da := am_congr w (am_one_right w (ad_axis w m)) m am_refl am_refl
  exact (l x y a).mpr ((ac_move w am_refl am_refl da).2 ((l x y d).mp ld))


/-- Every possible solution pair is obtained by evaluating the
    two actions on the same admissible input. -/
theorem act_criterion (s : rax_solution Q e K L) (zero : Origin Q o) :
    rax_solution Q i U V ↔ (Q i i ∨ ∃ n, IntrinsicSum Q i n o ∧ Q n i) ∧
    (∀ x y a, U x y a ↔ CellAction Q (CalFirst (Contact.Agree Q)) x y i a) ∧
    (∀ x y a, V x y a ↔ CellAction Q (CalSecond (Contact.Agree Q)) x y i a) := by
  constructor
  · intro t
    exact ⟨(act_unit s zero).mp ⟨U,V,t⟩,fun x y a => (act_read t x y a).1.symm,
      fun x y a => (act_read t x y a).2.symm⟩
  rintro ⟨hit,u,v⟩
  obtain ⟨_,_,t⟩ := (act_unit s zero).mpr hit
  exact cancel_graph t (fun x y a => (u x y a).trans (act_read t x y a).1)
    (fun x y a => (v x y a).trans (act_read t x y a).2)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHActLinks
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- In either face a link means that the whole action of the
    cell is zero. This expresses the link without any unit. -/
theorem act_links (s : rax_solution Q e K L) (x y : X) :
    (Links K x y ↔ (∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ Origin Q z)) ∧
    (Links L x y ↔ (∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) x y p z ↔ Origin Q z)) := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have zero := ra_origin w
  have vanishes (p z : X) : am_mul Q e o o p z ↔ Origin Q z :=
    ⟨fun h => (am_is_zero w).mpr ((am_zero w h).mpr (.inl am_refl)),
      fun h => .inl ⟨am_refl,(am_is_zero w).mp h⟩⟩
  obtain ⟨first,second⟩ := hs_links_cells w k l
  constructor
  · apply (first x y).trans
    refine ⟨?_,fun h => (act_read s x y o).1.mp ((h e o).mpr zero)⟩
    intro ko p z
    exact (act_cell s zero x y p z).1.trans
      ((act_apply w (compact_entries w k).2.1 ko).trans (vanishes p z))
  apply (second x y).trans
  refine ⟨?_,fun h => (act_read s x y o).2.mp ((h e o).mpr zero)⟩
  intro lo p z
  exact (act_cell s zero x y p z).2.trans
    ((act_apply w (partner_entries w l).2.1 lo).trans (vanishes p z))


/-- The zero relations of the two faces are individually fixed,
    even when the two units represent distinct rows. -/
theorem act_same_links (s : rax_solution Q e K L) (t : rax_solution Q i U V) :
    Equivalent (Links K) (Links U) ∧ Equivalent (Links L) (Links V) :=
  ⟨fun x y => (act_links s x y).1.trans (act_links t x y).1.symm,
    fun x y => (act_links s x y).2.trans (act_links t x y).2.symm⟩


/-- For either input sign the correct unit locus is the zero
    diagonal of the partner action. -/
theorem act_locus (s : rax_solution Q e K L) :
    (∃ U V, rax_solution Q i U V) ↔ Links L i i := by
  constructor
  · rintro ⟨U,V,t⟩
    exact ((act_same_links s t).2 i i).mpr (hs_face_order t).2
  intro hit
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  apply (act_unit s (ra_origin w)).mpr
  rcases au_pair w k l with h|h
  · obtain ⟨n,ni,contact⟩ := (h.2 i i).mpr hit
    exact .inr ⟨n,ni,w.1 _ _ contact⟩
  exact .inl ((h.1 i i).mpr hit)


/-- No unit, blank or sign must be selected before asking which
    marked graphs are solutions. This includes the converse. -/
theorem act_all (s : rax_solution Q e K L) :
    ∀ i U V, rax_solution Q i U V ↔
    (∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) i i p z ↔ Origin Q z) ∧
    (∀ x y a, U x y a ↔ CellAction Q (CalFirst (Contact.Agree Q)) x y i a) ∧
    (∀ x y a, V x y a ↔ CellAction Q (CalSecond (Contact.Agree Q)) x y i a) := by
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  intro i U V
  have test := ((act_unit (i:=i) s (ra_origin w)).symm.trans
    (act_locus s)).trans (act_links s i i).2
  exact (act_criterion s (ra_origin w)).trans (and_congr test Iff.rfl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHActCubic
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- On the full carrier an inverse coefficient exchanges the
    argument and the answer. -/
theorem act_reciprocal (w : rw_marked Q e o f M D P)
    (inv : am_mul Q e o c b e) :
    ∀ p z, am_mul Q e o c p z ↔ am_mul Q e o b z p := by
  have solve {a d x y : X} (ad : am_mul Q e o a d e)
      (dy : am_mul Q e o d x y) : am_mul Q e o a y x := by
    obtain ⟨t,at',_⟩ := am_total w (ad_axis w ad) y
    have xt := am_assoc w ad dy am_one_left at'
    exact am_move w at' am_refl am_refl (am_rev xt)
  exact fun _ _ => ⟨solve (am_reverse w inv),solve inv⟩


/-- At the opposite of the first argument the two coefficients
    are reciprocal. Zero has the stipulated zero value on both sides. -/
theorem act_pair (w : rw_marked Q e o f M D P) (k : ∀ x y a, K x y a ↔ ac_compact Q e o x y a)
    (l : ∀ x y a, L x y a ↔ ac_partner Q e o x y a)
    (xn : IntrinsicSum Q x n o) (xr : ap_value Q e o x y r) (shift : ac_shift Q e o r c) :
    K x y c ∧ ∃ b, L n y b ∧ ac_recip Q e o c b := by
  have kc := (k _ _ _).mpr ⟨r,xr,shift⟩
  obtain ⟨a,na,_⟩ := ap_total w n y
  obtain ⟨t,h⟩ := (an_group w).reversible.toProbeSum.total a r
  have to' := ap_unique w (ap_add w na xr (an_swap w xn) h) (ap_zero w y)
  have ar := (ag_rows w am_refl am_refl to').mp h
  obtain ⟨b,recip⟩ := ac_recip_total w ((compact_entries w k).1 x y c kc)
  exact ⟨kc,b,(l _ _ _).mpr ⟨a,r,c,na,ar,shift,recip⟩,recip⟩


/-- One coefficient c acts forward and backward. The pole branch
    is separate because the zero operator has no inverse. -/
theorem act_cubic_at (w : rw_marked Q e o f M D P) (k : ∀ x y a, K x y a ↔ ac_compact Q e o x y a)
    (l : ∀ x y a, L x y a ↔ ac_partner Q e o x y a)
    (xn : IntrinsicSum Q x n o) (xr : ap_value Q e o x y r) (shift : ac_shift Q e o r c) :
    (∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ am_mul Q e o c p z) ∧
    ((SameRow Q c o ∧ ∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ Origin Q z) ∨
      (¬ SameRow Q c o ∧ ∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ am_mul Q e o c z p)) := by
  have s := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k,l⟩)
  obtain ⟨kc,b,lb,inv⟩ := act_pair w k l xn xr shift
  have cell := act_cell s (ra_origin w)
  have second (p z : X) : CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ am_mul Q e o b p z :=
    (cell n y p z).2.trans (act_apply w (partner_entries w l).2.1 lb)
  refine ⟨fun p z => (cell x y p z).1.trans (act_apply w (compact_entries w k).2.1 kc),?_⟩
  rcases inv with ⟨co,bo⟩|m
  · refine .inl ⟨co,fun p z => (second p z).trans ?_⟩
    exact ⟨fun h => (am_is_zero w).mpr ((am_zero w h).mpr (.inl bo)),
      fun h => .inl ⟨bo,(am_is_zero w).mp h⟩⟩
  exact .inr ⟨fun co => am_one_live w ((am_zero w m).mpr (.inl co)),
    fun p z => (second p z).trans (act_reciprocal w m z p).symm⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHActDual
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- Either both opposed cells are zero, or they are exact inverse
    relations on all the original points. This statement contains
    neither scalar arithmetic nor a chosen axis in its conclusion. -/
theorem act_dual (s : rax_solution Q e K L) :
    ∀ x n y o, Origin Q o → IntrinsicSum Q x n o →
    ((∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ Origin Q z) ∧
      (∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ Origin Q z)) ∨
    (¬ (∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ Origin Q z) ∧
      ¬ (∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ Origin Q z) ∧
      ∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ CellAction Q (CalSecond (Contact.Agree Q)) n y z p) := by
  obtain ⟨u,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  intro x n y o zo xn
  have neg := (ag_rows w am_refl am_refl ((am_is_zero w).mp zo)).mp xn
  obtain ⟨r,xr,_⟩ := ap_total w x y
  obtain ⟨c,shift,ax⟩ := ac_shift_total w xr.1
  obtain ⟨first,other⟩ := act_cubic_at w k l neg xr shift
  rcases other with ⟨co,all⟩|⟨live,inv⟩
  · refine .inl ⟨fun p z => (first p z).trans ?_,all⟩
    exact ⟨fun h => (am_is_zero w).mpr ((am_zero w h).mpr (.inl co)),
      fun z => .inl ⟨co,(am_is_zero w).mp z⟩⟩
  have ce := am_one_right w ax
  refine .inr ⟨?_,?_,fun p z => (first p z).trans (inv z p).symm⟩
  · intro all
    exact live ((am_is_zero w).mp ((all e c).mp ((first e c).mpr ce)))
  intro all
  exact am_one_live w ((am_is_zero w).mp ((all c e).mp ((inv c e).mpr ce)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHShearTables
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- The two actions are expressed by the same iterate. The partner
    has a blank output at contact and reverses the opposed action
    elsewhere. The proof keeps the pole case explicit. -/
theorem shear_actions (s : rax_solution Q e K L) (loop : Q e e) :
    let step (x y p z : X) := ∃ a, ContactProduct Q x y p a ∧ IntrinsicSum Q p a z
    let C (x y p z : X) := ∃ a b, step x y p a ∧ step x y a b ∧ step x y b z
    let B (x y p z : X) := (Q x y ∧ Origin Q z) ∨
      (¬ Q x y ∧ ∃ b n, Origin Q b ∧ IntrinsicSum Q x n b ∧ C n y z p)
    Equivalent Q (Links L) ∧
    (∀ x y p z, C x y p z ↔ CellAction Q (CalFirst (Contact.Agree Q)) x y p z) ∧
    (∀ x y p z, B x y p z ↔ CellAction Q (CalSecond (Contact.Agree Q)) x y p z) := by
  intro step C B
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have side : Equivalent Q (Links L) :=
    ((hs_input_faces s).mp s).resolve_left (fun a => (hs_face_order s).1 ((a e e).mp loop))
  have first (x y p z : X) : C x y p z ↔ CellAction Q (CalFirst (Contact.Agree Q)) x y p z := by
    obtain ⟨⟨r,c,xr,rc⟩,power⟩ := bare_cubic w loop x y
    obtain ⟨n,xn,_⟩ := (an_group w).inverse x
    exact (shear_iteration w loop x y p z).symm.trans
      ((power r c xr rc p z).trans ((act_cubic_at w k l xn xr rc).1 p z).symm)
  refine ⟨side,first,?_⟩
  intro x y p z
  have pole := (side x y).trans (act_links s x y).2
  constructor
  · rintro (⟨edge,blank⟩|⟨off,b,n,zero,neg,hit⟩)
    · exact (pole.mp edge p z).mpr blank
    rcases act_dual s n x y b zero (an_swap w neg) with ⟨_,all⟩|⟨_,_,inv⟩
    · exact (off (pole.mpr all)).elim
    exact (inv z p).mp ((first n y z p).mp hit)
  intro h
  obtain ⟨n,neg,_⟩ := (an_group w).inverse x
  rcases act_dual s n x y o (ra_origin w) (an_swap w neg) with ⟨_,all⟩|⟨_,live,inv⟩
  · exact .inl ⟨pole.mpr all,(all p z).mp h⟩
  exact .inr ⟨fun edge => live (pole.mp edge),o,n,ra_origin w,neg,
    (first n y z p).mpr ((inv z p).mpr h)⟩


/-- All possible normalizations and every entry at each of them.
    Neither the perpendicular motion nor a test pair occurs in the answer. -/
theorem shear_tables (joint : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t)
    (side : (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∨
      (∀ b n u, Origin Q b → IntrinsicSum Q n u b → ¬ Q n u)) :
    let step (x y p z : X) := ∃ a, ContactProduct Q x y p a ∧ IntrinsicSum Q p a z
    let C (x y p z : X) := ∃ a b, step x y p a ∧ step x y a b ∧ step x y b z
    let B (x y p z : X) := (Q x y ∧ Origin Q z) ∨
      (¬ Q x y ∧ ∃ b n, Origin Q b ∧ IntrinsicSum Q x n b ∧ C n y z p)
    (∀ i, (∃ U V, rax_solution Q i U V) ↔ Q i i) ∧
    ∀ i U V, rax_solution Q i U V ↔ Q i i ∧
      (∀ x y z, U x y z ↔ C x y i z) ∧ (∀ x y z, V x y z ↔ B x y i z) := by
  intro step C B
  obtain ⟨loop,K,L,s⟩ := contact_direction_iff.mp (shear_direction joint side)
  obtain ⟨links,first,second⟩ := shear_actions s loop
  refine ⟨fun i => (act_locus s).trans (links i i).symm,?_⟩
  intro i U V
  apply (act_all s i U V).trans
  exact and_congr ((links i i).trans (act_links s i i).2).symm
    (and_congr
      ⟨fun a x y z => (a x y z).trans (first x y i z).symm,
        fun a x y z => (a x y z).trans (first x y i z)⟩
      ⟨fun a x y z => (a x y z).trans (second x y i z).symm,
        fun a x y z => (a x y z).trans (second x y i z)⟩)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHIncidencePath
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
variable {X : Type}

/-- Two points share a test. The proposed outputs share another
    test in that very direction. Only points are quantified. -/
def SharedContact (Q : X → X → Prop) (e a x u : X) :=
  Contact.A Q x u ∧ ∃ t s, Q e t ∧ Q x t ∧ Contact.A Q t s ∧ Q a s ∧ Q u s


/-- Compare at most two shared contacts, starting at e and a.
    Blanks have no such path and correspond to blanks. -/
def ContactPath (Q : X → X → Prop) (e a x u : X) :=
  (∀ k, Contact.A Q k x ↔ Contact.A Q k u) ∧
    (((∀ t, ¬ Q x t) ∧ (∀ t, ¬ Q u t)) ∨
      ∃ z b, SharedContact Q e a z b ∧ SharedContact Q z b x u)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSharedTests
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
variable {X : Type}

/-- For two rows sharing t, their outputs share some s retaining
    each direction of t. The witness can depend on both rows and
    both outputs. No second path or simultaneous choice occurs. -/
def KeepsShared (Q : X → X → Prop) (e a : X) :=
  (∀ x, ∃ u, ContactPath Q e a x u) ∧
  ∀ x y t u v, Q x t → Q y t → ContactPath Q e a x u → ContactPath Q e a y v →
    ∃ s, (∀ k, Contact.A Q k t → Contact.A Q k s) ∧ Q u s ∧ Q v s


/-- Repeat one comparison. The input asks for no companion. -/
def SharedReturn (Q : X → X → Prop) (e x : X) :=
  (∀ t, ¬ Q x t) ∨
  ∃ a u, KeepsShared Q e a ∧ ContactPath Q e a x u ∧ ContactPath Q e a u e

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHInwardTests
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
variable {X : Type}

/-- Each slot has an answer. A contact must give a contact. -/
def SendsContacts (Q : X → X → Prop) (e a b : X) :=
  (∀ x, ∃ u v, ContactPath Q e a x u ∧ ContactPath Q e b x v) ∧
  ∀ x y u v, ContactPath Q e a x u → ContactPath Q e b y v → Q x y → Q u v


/-- Repeat the first comparison from the point being tested to
    the unit. No inverse, surjectivity or reflection test occurs. -/
def ReachesUnit (Q : X → X → Prop) (e x : X) :=
  (∀ t, ¬ Q x t) ∨
  ∃ a b u, SendsContacts Q e a b ∧ ContactPath Q e a x u ∧ ContactPath Q e a u e

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHIncidenceTests
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
variable {X : Type}

/-- Both positions in a comparison can be read before and after.
    The value of each comparison stays exactly the same. -/
def PathReturn (Q : X → X → Prop) (e a b : X) :=
  (∀ x, ∃ u v, ContactPath Q e a x u ∧ ContactPath Q e b x v) ∧
  (∀ x, ∃ u v, ContactPath Q e a u x ∧ ContactPath Q e b v x) ∧
  ∀ x y u v, ContactPath Q e a x u → ContactPath Q e b y v → (Q x y ↔ Q u v)


/-- Which direction is recovered by repeating the same comparison?
    All the variables here are points. -/
def PathAxis (Q : X → X → Prop) (e x : X) :=
  (∀ t, ¬ Q x t) ∨
  ∃ a b, PathReturn Q e a b ∧ ContactPath Q e a e a ∧ ContactPath Q e a a x


/-- Compare two cells using every possible image of the reference.
    No totality or preservation test is made inside this formula. -/
def PathMatch (Q : X → X → Prop) (e x y p q : X) :=
  ∀ a i j, ContactPath Q e a e a → ContactPath Q e a x i →
    ContactPath Q e a p j → (Q i y ↔ Q j q)


/-- Perpendicular comparison using the directions (4) and point paths. -/
def PathTurn (Q : X → X → Prop) (f e x u : X) :=
  (∀ t, Contact.A Q x t → ¬ Q u t) ∧
    ∀ p q, Q p f → Q q e → (∀ t, Contact.A Q p t → ¬ Q q t) → PathMatch Q e u q p x

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRecoveryTests
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop}

/-- The two-step coverage of a direction is forced by returning
    the cell and its readings. No change of coordinates is specified. -/
theorem recovery_axis (cells : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a)) :
    ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a := by
  obtain ⟨sym,loop,whole⟩ := self_return_iff.mp cells
  have run := ((raw_whole sym loop).mp whole).1
  intro a
  constructor
  · intro ea
    rcases repeat_roots sym loop run a (frame_direction.mp ea) with blank|⟨H,G,u,p,eu,ua⟩
    · exact .inl blank
    exact .inr ⟨H,G,u,repeat_paired.mpr p,eu,ua⟩
  rintro (blank|⟨H,G,u,p,eu,ua⟩)
  · exact .inr (fun ⟨t,_,at'⟩ => blank t at')
  exact (p.1.2.2 ua e).mp ((p.1.2.2 eu e).mp (.inl (fun _ => Iff.rfl)))


/-- At the same two contacts, the local comparison rule actually
    is a perpendicular motion. Its inverse is three forward steps.
    No search for an extension to a global transformation is needed. -/
theorem recovery_motion (cells : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a))
    (ff : Q f f) (step : (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v))
    (point : (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    hs_perp_motion Q (TestAt Q f e) ∧ TestAt Q f e f e ∧
    (∀ x y, TestAt Q f e x y ↔
      ∃ z u, TestAt Q f e y z ∧ TestAt Q f e z u ∧ TestAt Q f e u x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    DirectionTests Q e := by
  obtain ⟨sym,loop,_⟩ := self_return_iff.mp cells
  have roots := recovery_axis cells
  have share := blank_restrict point
  have small := blank_pre share
  obtain ⟨_,o,zero⟩ := blank_start sym loop roots step small
  obtain ⟨rot,across⟩ := blank_motion sym loop ff roots step small
  exact ⟨rot,across,blank_inverse sym loop ff roots step small,blank_point zero share,
    blank_recover ⟨sym,loop,roots,f,ff,step,share⟩⟩


/-- Characterize normalized solutions by three comparison laws.
    The relations LocalStep and TestAt are fixed formulas on Q. -/
theorem recovery_tests :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) := by
  constructor
  · rintro ⟨loop,K,L,s⟩
    obtain ⟨sym,_,roots,f,ff,step,share⟩ := blank_criterion.mp ⟨loop,K,L,s⟩
    obtain ⟨o,f',M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
    exact ⟨(shear_supply w loop).1,f,ff,step,blank_complete sym loop ff roots step share⟩
  rintro ⟨cells,f,ff,step,point⟩
  exact contact_direction_iff.mp (recovery_motion cells ff step point).2.2.2.2

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHIncidencePin
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- If two inputs share a test, a prescribed output for the first
    fixes the second output up to equality of rows. -/
theorem incidence_pin (sym : ∀ x y, Q x y → Q y x)
    (p : Contact.Paired Q H G) (ek : H e k) (ka : Contact.Row Q k a)
    (xi : H x i) (h : SharedContact Q e a x u) : Contact.Row Q i u := by
  obtain ⟨xu,t,s,et,xt,ts,as',us⟩ := h
  obtain ⟨v,tv⟩ := p.2.1.1 t
  have sv := (p.2.1.2.2 tv s).mp (local_incidence ts)
  have vs := ge_touch (frame_direction.mp (local_incidence sv))
    (sym _ _ ((p.2.2 ek tv).mp et)) (sym _ _ ((ka s).mpr as'))
  have iu := local_incidence ((p.1.2.2 xi u).mp (local_incidence xu))
  exact ge_touch (frame_direction.mp iu)
    (sym _ _ ((vs i).mp (sym _ _ ((p.2.2 xi tv).mp xt)))) us


/-- A path cannot change the output of a paired comparison, even
    when the intermediate point has multiple names. -/
theorem incidence_unique (sym : ∀ x y, Q x y → Q y x)
    (p : Contact.Paired Q H G) (ea : H e a) (xi : H x i)
    (path : ContactPath Q e a x u) : Contact.Row Q i u := by
  rcases path.2 with ⟨zx,zu⟩|⟨z,b,l,r⟩
  · have zi := (sc_origin (repeat_paired.mp p) xi).mp zx
    exact fun t => ⟨fun it => (zi t it).elim,fun ut => (zu t ut).elim⟩
  obtain ⟨c,zc⟩ := p.1.1 z
  exact incidence_pin sym p zc (incidence_pin sym p ea (fun _ => Iff.rfl) zc l) xi r


/-- A change carries any shared test to a test in its direction. -/
theorem incidence_share (p : Contact.Paired Q H G) (ea : H e a) (xu : H x u)
    (together : ∃ t, Q e t ∧ Q x t) : SharedContact Q e a x u := by
  obtain ⟨t,et,xt⟩ := together
  obtain ⟨s,ts⟩ := p.2.1.1 t
  exact ⟨(p.1.2.2 xu x).mp (.inl (fun _ => Iff.rfl)),t,s,et,xt,
    (p.2.1.2.2 ts t).mp (.inl (fun _ => Iff.rfl)),(p.2.2 ea ts).mp et,(p.2.2 xu ts).mp xt⟩


/-- The existence of paths for one change suffices for every change. -/
theorem incidence_lift (p : Contact.Paired Q H G) (ea : H e a) (xu : H x u)
    (route : ContactPath Q e b x v) : ContactPath Q e a x u := by
  refine ⟨p.1.2.2 xu,?_⟩
  rcases route.2 with ⟨zx,_⟩|⟨z,_,⟨_,t,_,et,zt,_⟩,⟨_,s,_,zs,xs,_⟩⟩
  · exact .inl ⟨zx,(sc_origin (repeat_paired.mp p) xu).mp zx⟩
  obtain ⟨c,zc⟩ := p.1.1 z
  exact .inr ⟨z,c,incidence_share p ea zc ⟨t,et,zt⟩,incidence_share p zc xu ⟨s,zs,xs⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHIncidenceCoverage
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Every nonblank point can be reached through at most two shared
    tests. The auxiliary transverse point is obtained from the solution. -/
theorem incidence_cover (w : rw_marked Q e o f M D P) (x : X) :
    Origin Q x ∨ ∃ z, (∃ t, Q e t ∧ Q z t) ∧ ∃ t, Q z t ∧ Q x t := by
  have ne : ¬ Origin Q e := fun z => am_one_live w ((am_is_zero w).mp z)
  rcases self_dichotomy w e x with along|⟨t,et,xt⟩
  · rcases ag_classify w x with z|⟨t,xt⟩
    · exact .inl z
    obtain ⟨_,_,p,ex⟩ := rsl_orbit w ne (fun z => z t xt) (frame_direction.mp along)
    have off : ¬ Contact.A Q e f := by
      intro ef
      have miss := (spin_quiet w.1).mp
        ((rsl_reverse_line w e).mpr (total_aligned_flip (frame_direction.mp ef)))
      obtain ⟨n,en,_⟩ := (an_group w).inverse e
      rcases an_contact w en with h|h
      · exact miss e (.inl (fun _ => Iff.rfl)) h
      exact miss n (frame_direction.mpr (an_axis w en).1) (w.1 _ _ h)
    have ef := (self_dichotomy w e f).resolve_left off
    have fx := (self_dichotomy w f x).resolve_left
      (fun a => off (local_incidence (((repeat_paired.mpr p).1.2.2 ex f).mpr a)))
    exact .inr ⟨f,ef,fx⟩
  exact .inr ⟨e,⟨t,et,et⟩,t,et,xt⟩


/-- The identity needs no choices of representatives. -/
theorem incidence_identity (w : rw_marked Q e o f M D P) (x : X) :
    ContactPath Q e e x x := by
  refine ⟨fun _ => Iff.rfl,?_⟩
  rcases incidence_cover w x with z|⟨b,l,r⟩
  · exact .inl ⟨z,z⟩
  have p := repeat_paired.mpr (sc_refl Q)
  exact .inr ⟨b,b,incidence_share p rfl rfl l,incidence_share p rfl rfl r⟩


/-- Realize the full path comparison from a pair already carrying
    the reference to a and b. This step only uses the route at each
    point and symmetry, with no geometric premise. -/
theorem incidence_pair (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ContactPath Q e e x x)
    (p : Contact.Paired Q H G) (ea : H e a) (eb : G e b) :
    Contact.Paired Q (ContactPath Q e a) (ContactPath Q e b) := by
  have move {A B : X → X → Prop} {c : X} (r : Contact.Paired Q A B) (ec : A e c) :
      Contact.Motion Q (ContactPath Q e c) := by
    refine ⟨?_,?_,fun h => h.1⟩
    · intro x
      obtain ⟨u,xu⟩ := r.1.1 x
      exact ⟨u,incidence_lift r ec xu (cover x)⟩
    intro u
    obtain ⟨x,xu⟩ := r.1.2.1 u
    exact ⟨x,incidence_lift r ec xu (cover x)⟩
  have q := repeat_paired.mpr (sc_swap sym (repeat_paired.mp p))
  refine ⟨move p ea,move q eb,?_⟩
  intro x y u v xu yv
  obtain ⟨i,xi⟩ := p.1.1 x
  obtain ⟨j,yj⟩ := p.2.1.1 y
  have iu := incidence_unique sym p ea xi xu
  have jv := incidence_unique sym q eb yj yv
  exact (p.2.2 xi yj).trans ((iu j).trans (rw_column sym jv))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHIncidenceAxis
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- For the two paths, the entrywise test is exactly the old
    comparison condition. Neither implication uses geometry. -/
theorem incidence_return :
    PathReturn Q e a b ↔ Contact.Paired Q (ContactPath Q e a) (ContactPath Q e b) := by
  constructor
  · rintro ⟨left,right,same⟩
    refine ⟨⟨?_,?_,fun h => h.1⟩,⟨?_,?_,fun h => h.1⟩,fun h k => same _ _ _ _ h k⟩
    · intro x
      obtain ⟨u,_,xu,_⟩ := left x
      exact ⟨u,xu⟩
    · intro x
      obtain ⟨u,_,ux,_⟩ := right x
      exact ⟨u,ux⟩
    · intro x
      obtain ⟨_,v,_,xv⟩ := left x
      exact ⟨v,xv⟩
    intro x
    obtain ⟨_,v,_,vx⟩ := right x
    exact ⟨v,vx⟩
  intro p
  refine ⟨?_,?_,fun _ _ _ _ h k => p.2.2 h k⟩
  · intro x
    obtain ⟨u,xu⟩ := p.1.1 x
    obtain ⟨v,xv⟩ := p.2.1.1 x
    exact ⟨u,v,xu,xv⟩
  intro x
  obtain ⟨u,ux⟩ := p.1.2.1 x
  obtain ⟨v,vx⟩ := p.2.1.2.1 x
  exact ⟨u,v,ux,vx⟩


/-- The direction reconstructed from tests is always contained in (4). -/
theorem incidence_along (h : PathAxis Q e x) : Contact.A Q e x := by
  rcases h with z|⟨a,_,_,ea,ax⟩
  · exact .inr (fun ⟨t,_,xt⟩ => z t xt)
  exact (ax.1 e).mp ((ea.1 e).mp (.inl (fun _ => Iff.rfl)))


/-- The original two-step condition now follows by specializing
    explicit paths. This direction does not assume a solution. -/
theorem incidence_roots (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) :
    ∀ x, Contact.A Q e x ↔ (Origin Q x ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u x) := by
  intro x
  constructor
  · intro ex
    rcases axis x ex with z|⟨a,b,r,ea,ax⟩
    · exact .inl z
    exact .inr ⟨_,_,a,incidence_return.mp r,ea,ax⟩
  rintro (z|⟨H,G,u,p,eu,ux⟩)
  · exact .inr (fun ⟨t,_,xt⟩ => z t xt)
  exact (p.1.2.2 ux e).mp ((p.1.2.2 eu e).mp (.inl (fun _ => Iff.rfl)))


/-- Conversely, the solution supplies both images of the same
    reference. No specific change has to be encoded or chosen. -/
theorem incidence_axis (s : rax_solution Q e K L) (loop : Q e e) :
    ∀ x, Contact.A Q e x ↔ PathAxis Q e x := by
  obtain ⟨cells,_⟩ := recovery_tests.mp ⟨loop,K,L,s⟩
  have sym := (self_return_iff.mp cells).1
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have cover := incidence_identity w
  intro x
  refine ⟨?_,incidence_along⟩
  intro ex
  rcases (recovery_axis cells x).mp ex with z|⟨H,G,a,p,ea,ax⟩
  · exact .inl z
  obtain ⟨b,eb⟩ := p.2.1.1 e
  exact .inr ⟨a,b,incidence_return.mpr (incidence_pair sym cover p ea eb),
    incidence_lift p ea ea (cover e),incidence_lift p ea ax (cover a)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHIncidenceMatch
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Two uses of a returning path realize any live name on (4).
    A bare name, including a repeated one, suffices. -/
theorem incidence_reach (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (ex : Contact.A Q e x) :
    Origin Q x ∨ ∃ H G, Contact.Paired Q H G ∧ H e x := by
  rcases (incidence_roots axis x).mp ex with z|⟨H,G,u,p,eu,ux⟩
  · exact .inl z
  have q := repeat_paired.mp p
  exact .inr ⟨_,_,repeat_paired.mpr (sc_join q q),u,eu,ux⟩


/-- Coverage follows already from applying the direction test to
    the mark itself. -/
theorem incidence_routes (loop : Q e e) (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) :
    ∀ x, ContactPath Q e e x x := by
  rcases axis e (.inl (fun _ => Iff.rfl)) with z|⟨_,_,r,_⟩
  · exact (z e loop).elim
  intro x
  obtain ⟨_,_,h,_⟩ := r.1 x
  exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl h


/-- Every image of the mark having a local path extends to a pair
    returning the entire table. No global motion is an input. -/
theorem incidence_extend (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) (ea : ContactPath Q e a e a) :
    ∃ b, PathReturn Q e a b := by
  rcases incidence_reach axis ((ea.1 e).mp (.inl (fun _ => Iff.rfl))) with z|⟨H,G,p,hit⟩
  · rcases ea.2 with ⟨zero,_⟩|⟨_,_,⟨_,_,s,_,_,_,h,_⟩,_⟩
    · exact (zero e loop).elim
    exact (z s h).elim
  obtain ⟨b,eb⟩ := p.2.1.1 e
  exact ⟨b,incidence_return.mpr (incidence_pair sym (incidence_routes loop axis) p hit eb)⟩


/-- Coverage and extension have distinct suppliers before and after
    constructing the solution. The same path test applies to both. -/
theorem incidence_compare (all : ∀ i, ContactPath Q e e i i)
    (extend : ∀ a, ContactPath Q e a e a → ∃ b, PathReturn Q e a b) :
    Contact.Match Q x y u v ↔ PathMatch Q e x y u v := by
  constructor
  · intro h a i j ea xi uj
    obtain ⟨_,r⟩ := extend a ea
    exact h _ _ (incidence_return.mp r) i j xi uj
  intro h H G p i j xi uj
  obtain ⟨a,ea⟩ := p.1.1 e
  exact h a i j (incidence_lift p ea ea (all e))
    (incidence_lift p ea xi (all x)) (incidence_lift p ea uj (all u))


/-- Comparison by all paired changes is equivalent to comparison
    by point paths. The proof uses only symmetry and the direction
    test at a diagonal contact, before the local step or point law. -/
theorem incidence_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) :
    Contact.Match Q x y u v ↔ PathMatch Q e x y u v :=
  incidence_compare (incidence_routes loop axis) (fun _ => incidence_extend sym loop axis)


theorem incidence_turn (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) :
    TestAt Q f e x u ↔ PathTurn Q f e x u := by
  constructor
  · exact fun h => ⟨(spin_quiet sym).mp h.1,fun p q pf qe silent =>
      (incidence_match sym loop axis).mp (h.2 p q pf qe ((spin_quiet sym).mpr silent))⟩
  exact fun h => ⟨(spin_quiet sym).mpr h.1,fun p q pf qe silent =>
    (incidence_match sym loop axis).mpr (h.2 p q pf qe ((spin_quiet sym).mp silent))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHInwardPaths
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A change of name at the output does not change a path. -/
theorem inward_name (xu : ContactPath Q e a x u) (uv : Contact.Row Q u v) :
    ContactPath Q e a x v := by
  have keep (k : X) : Contact.A Q k u ↔ Contact.A Q k v := by
    constructor
    · rintro (same|away)
      · exact .inl (fun t => (uv t).symm.trans (same t))
      exact .inr (fun ⟨t,kt,vt⟩ => away ⟨t,kt,(uv t).mpr vt⟩)
    rintro (same|away)
    · exact .inl (fun t => (uv t).trans (same t))
    exact .inr (fun ⟨t,kt,ut⟩ => away ⟨t,kt,(uv t).mp ut⟩)
  refine ⟨fun k => (xu.1 k).trans (keep k),?_⟩
  rcases xu.2 with ⟨zx,zu⟩|⟨z,b,l,h,t,s,zt,xt,ts,bs,us⟩
  · exact .inl ⟨zx,fun t vt => zu t ((uv t).mpr vt)⟩
  exact .inr ⟨z,b,l,(keep x).mp h,t,s,zt,xt,ts,bs,(uv s).mp us⟩


theorem inward_blank (xu : ContactPath Q e a x u) (zx : Origin Q x) : Origin Q u := by
  rcases xu.2 with ⟨_,zu⟩|⟨_,_,_,_,t,_,_,xt,_⟩
  · exact zu
  exact (zx t xt).elim


/-- For the proof only. The two relations may be compositions of
    paths. No reverse property of either slot is required. -/
def Transmits (Q H G : X → X → Prop) :=
  (∀ x, ∃ u, H x u) ∧ (∀ x, ∃ u, G x u) ∧
  (∀ {x u}, H x u → (∀ k, Contact.A Q k x → Contact.A Q k u) ∧ (Origin Q x → Origin Q u)) ∧
  (∀ {x u}, G x u → (∀ k, Contact.A Q k x → Contact.A Q k u) ∧ (Origin Q x → Origin Q u)) ∧
  ∀ {x y u v}, H x u → G y v → Q x y → Q u v


theorem inward_send (h : SendsContacts Q e a b) :
    Transmits Q (ContactPath Q e a) (ContactPath Q e b) := by
  refine ⟨?_,?_,fun p => ⟨fun k => (p.1 k).mp,inward_blank p⟩,
    fun p => ⟨fun k => (p.1 k).mp,inward_blank p⟩,
    fun p q => h.2 _ _ _ _ p q⟩
  · intro x
    obtain ⟨u,_,h,_⟩ := h.1 x
    exact ⟨u,h⟩
  intro x
  obtain ⟨_,v,_,h⟩ := h.1 x
  exact ⟨v,h⟩


theorem inward_chain (p : Transmits Q H G) (q : Transmits Q A B) :
    Transmits Q (fun x y => ∃ u, H x u ∧ A u y) (fun x y => ∃ u, G x u ∧ B u y) := by
  obtain ⟨left,right,keep,other,hit⟩ := p
  obtain ⟨first,second,test,aux,edge⟩ := q
  constructor
  · intro x
    obtain ⟨u,xu⟩ := left x
    obtain ⟨y,uy⟩ := first u
    exact ⟨y,u,xu,uy⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    obtain ⟨u,xu⟩ := right x
    obtain ⟨y,uy⟩ := second u
    exact ⟨y,u,xu,uy⟩
  · rintro x y ⟨u,h,k⟩
    exact ⟨fun t a => (test k).1 t ((keep h).1 t a),fun z => (test k).2 ((keep h).2 z)⟩
  · rintro x y ⟨u,h,k⟩
    exact ⟨fun t a => (aux k).1 t ((other h).1 t a),fun z => (aux k).2 ((other h).2 z)⟩
  rintro x y u v ⟨_,h,k⟩ ⟨_,a,b⟩ r
  exact edge k b (hit h a r)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
