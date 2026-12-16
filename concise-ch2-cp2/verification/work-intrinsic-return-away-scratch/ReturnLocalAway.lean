import ReturnLocalTurns

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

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

/-- The stationary case needs turns only for contacts with e. -/
theorem aw_stationary (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (back : sx_quiet Q f e) (d : Bridge Q Q D) (fe : D f e)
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
  apply lc_stationary sym step free _ ⟨f,D,q,d,fe,test⟩ miss fixed t ot
  intro x xe
  obtain ⟨a,H,v,xa,ea⟩ := loc x xe
  exact ⟨a,H,v,xa,ea,fun eq => aw_exclude sym de step.1 ey step.2.1 loc axis d fe back one v (eq ▸ xa) xe⟩

/-- Under full coverage a failure to turn y would exclude every
shared neighbour with e. That makes y itself radial, a contradiction. -/
theorem aw_weak (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (y : X) : ¬¬ ∃ b D, Bridge Q Q D ∧ D y b ∧ Aligned Q e b := by
  have src (x : X) (xe : Q x e) :
      ∃ a D, Bridge Q Q D ∧ D x a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨a,D,d,xa,ea⟩ := loc _ xe
    exact ⟨a,D,d,xa,ex_cover_axis axes ea⟩
  intro no
  apply no
  have r : Radial Q e y := by
    right
    rintro ⟨x,ex,yx⟩
    obtain ⟨a,D,d,xa,_,_,m,ea⟩ := src x (sym _ _ ex)
    obtain ⟨w,yw⟩ := d.left y
    obtain ⟨b,U,u,wb,eb⟩ := lc_touch sym src m ea ((d.edge yw xa).mp yx)
    exact no ⟨_,_,rr_compose d u,⟨w,yw,wb⟩,eb⟩
  exact ⟨y,Eq,⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,
    rfl,y,r,fun _ => Iff.rfl⟩

/-- If e was its own exception the occupied radial probe t cannot be
e. Retargeting at t places the pin back at the reference. -/
theorem aw_no_cover (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (pos : ∃ G u, sc_pair Q G G ∧ G e u ∧ Q e u)
    (quiet : sx_quiet Q e f) (axis : pj_axis Q e o)
    (pins : ∀ a, Radial Q e a → a=o ∨ ∃ k, Q a k ∧
      ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=a) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a := by
  intro axes
  have turn := aw_weak sym axes loc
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

/-- No image of a contact is required to avoid the marked exception.
After proving that the exception has an empty row this avoidance
follows at every contact. -/
theorem aw_turns (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (pos : ∃ G u, sc_pair Q G G ∧ G e u ∧ Q e u ∧
      (e≠o → ∀ z, sx_next Q (sx_quiet Q e) z → Q z u → z=e))
    (trial : ∃ f D, sx_quiet Q e f ∧ sx_quiet Q f e ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D ∧
      ∀ a, Radial Q e a → a=o ∨ ∃ k, Q a k ∧ ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=a) :
    e≠o ∧ Origin Q o ∧ co_turns Q e o := by
  obtain ⟨f,D,q,back,d,fe,t,pins⟩ := trial
  have hit : ∃ G u, sc_pair Q G G ∧ G e u ∧ Q e u := by
    obtain ⟨G,u,p,eu,meet,_⟩ := pos
    exact ⟨G,u,p,eu,meet⟩
  have no := aw_no_cover sym step loc hit q (co_axis t) pins
  have axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a :=
    fun _ r => (co_axis t _ r).imp id And.left
  obtain ⟨ne,miss,_,fixed⟩ := cf_exception no axis
  have test : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D :=
    ⟨f,D,q,d,fe,t⟩
  have free := cf_free sym step ne test
  have zero : Origin Q o := by
    intro z oz
    have move : ¬ rb_still Q e := fun v =>
      aw_stationary sym step free loc q back d fe t pos miss v z oz
    exact cf_moving sym step test axis fixed move z oz
  refine lc_turns sym step ?_ hit ⟨f,D,q,d,fe,t,pins⟩
  intro x xe
  obtain ⟨a,H,h,xa,ea⟩ := loc x xe
  exact ⟨a,H,h,xa,ea,fun eq => (h.origin xa).mpr (eq.symm ▸ zero) e xe⟩


#print axioms aw_fixed
#print axioms aw_free
#print axioms aw_change
#print axioms aw_contact
#print axioms aw_const
#print axioms aw_count
#print axioms aw_rotation
#print axioms aw_exclude
#print axioms aw_stationary
#print axioms aw_weak
#print axioms aw_no_cover
#print axioms aw_turns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
