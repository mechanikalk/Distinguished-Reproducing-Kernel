import ArrowPaired

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q R M D P : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d x y z : X}

/-- Keep the generated outputs forced by two inputs in every context.
No ordering of the inputs or indication of the emitting face is recorded. -/
def thermal_rebuild_trace (F : (X → Prop) → X → Prop) (H : X → Prop) (x y z : X) : Prop :=
  H z ∧ ∀ U : X → Prop, U x → U y → F U z

/-- The decoder uses only the ternary relation. -/
def thermal_rebuild_contact (T : X → X → X → Prop) (x y : X) : Prop :=
  ∃ b, T x y b ∧ ∀ z, T b b z → ∀ a, T a a z

/-- One pair suffices to force an output. Different pairs may force the same output.
This proves the relation keeps exactly the generated part of the operator. -/
theorem thermal_rebuild_context (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (H U : X → Prop) (z : X) :
    let F := PairedOutputs Q e o K L
    (H z ∧ F U z) ↔ ∃ x y, U x ∧ U y ∧ thermal_rebuild_trace F H x y z := by
  intro F
  constructor
  · rintro ⟨hz,⟨x,y,ux,uy,hit⟩|⟨u,v,⟨bu,x,i,ux,xi,ui⟩,⟨bv,y,j,uy,yj,vj⟩,hit⟩⟩
    · exact ⟨x,y,ux,uy,hz,fun _ ax ay => .inl ⟨x,y,ax,ay,hit⟩⟩
    exact ⟨x,y,ux,uy,hz,fun _ ax ay => .inr
      ⟨u,v,⟨bu,x,i,ax,xi,ui⟩,⟨bv,y,j,ay,yj,vj⟩,hit⟩⟩
  rintro ⟨x,y,ux,uy,hz,out⟩
  exact ⟨hz,out U ux uy⟩

/-- The common singleton outputs are precisely the unit row. Among reached
rows, only the blank has no other singleton output. Its appearance on a
pair detects exactly the compact contact relation. -/
theorem thermal_rebuild_detect (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let F := PairedOutputs Q e o K L
    let H := ReachedRows Q e o K L
    let T := thermal_rebuild_trace F H
    (∀ i, (∀ a, T a a i) ↔ SameRow Q e i) ∧
    (∀ b, (H b ∧ ∀ z, T b b z → ∀ a, T a a z) ↔ SameRow Q o b) ∧
    Equivalent (thermal_rebuild_contact T) (Links K) := by
  intro F H T
  obtain ⟨he,fixH,_⟩ := thermal_pair_least w ee kc lp
  have origin := (thermal_reached_fixed w K L).1
  have alone : ∀ z, F (SameRow Q o) z → SameRow Q e z := by
    rintro z (⟨u,v,ou,_,hit⟩|⟨u,v,mu,_,hit⟩)
    · exact thermal_empty_print w kc lp (.inl ou) (.inl hit)
    have ou : SameRow Q o u := by
      rcases thermal_empty_matched w kc lp (U':=fun _ => False)
        (fun _ ox => .inr ox) mu with ⟨_,_,_,absurd,_,_⟩|valid
      · exact False.elim absurd
      exact valid
    exact thermal_empty_print w kc lp (.inl ou) (.inr hit)
  have unit : ∀ i, (∀ a, T a a i) ↔ SameRow Q e i := by
    intro i
    constructor
    · exact fun h => alone i ((h o).2 _ am_refl am_refl)
    intro ei a
    exact ⟨(fixH i).mp (thermal_pair_unit w kc lp he i ei),
      fun _ ha _ => thermal_pair_unit w kc lp ha i ei⟩
  have blank : ∀ b, (H b ∧ ∀ z, T b b z → ∀ a, T a a z) ↔ SameRow Q o b := by
    intro b
    constructor
    · rintro ⟨hb,only⟩
      obtain ⟨d,bd,_⟩ := (compact_entries w kc).2.2 b
      have hd := (fixH d).mp (.inl ⟨b,b,hb,hb,bd⟩)
      have ed := (unit d).mp (only d ⟨hd,fun _ ub _ => .inl ⟨b,b,ub,ub,bd⟩⟩)
      exact am_rev ((shell_unit (x:=b) w kc lp).1.mp
        ((kc _ _ _).mpr ((ac_move w am_refl am_refl (am_rev ed)).1 ((kc _ _ _).mp bd))))
    exact fun ob => ⟨origin b ob,fun z hit => (unit z).mpr (alone z (hit.2 _ ob ob))⟩
  refine ⟨unit,blank,?_⟩
  have cells := (hs_links_cells w kc lp).1
  have noDiag : ∀ u, ¬ K u u o := by
    intro u hit
    obtain ⟨d,ud,pos⟩ := (compact_entries w kc).2.2 u
    exact pos.2 ((compact_entries w kc).2.1 u u d o ud hit)
  intro x y
  constructor
  · rintro ⟨b,hit,only⟩
    have bo := am_rev ((blank b).mp ⟨hit.1,only⟩)
    rcases hit.2 (fun t => SameRow Q t x ∨ SameRow Q t y) (.inl am_refl) (.inr am_refl)
        with ⟨u,v,hu,hv,k⟩|⟨u,v,mu,mv,l⟩
    · have send : ∀ {r s}, SameRow Q u r → SameRow Q v s → K r s o :=
        fun hr hs => (kc _ _ _).mpr ((ac_move w hr hs bo).1 ((kc _ _ _).mp k))
      rcases hu with ux|uy <;> rcases hv with vx|vy
      · exact False.elim (noDiag x (send ux vx))
      · exact (cells x y).mpr (send ux vy)
      · exact ((cells y x).mpr (send uy vx)).elim Or.inr Or.inl
      exact False.elim (noDiag y (send uy vy))
    have uv := ((ac_partner_zero w ((lp _ _ _).mp l)).1 ee).mp bo
    exact False.elim (rball_avoid w mu.1 mv.1 ((thermal_contact_one w ee).mp uv))
  intro link
  exact ⟨o,⟨origin o am_refl,fun _ ux uy =>
    .inl ⟨x,y,ux,uy,(cells x y).mp link⟩⟩,((blank o).mpr am_refl).2⟩

/-- Two inputs can be interchanged in every comparison of the trace
exactly when the original relation could not distinguish them. -/
theorem thermal_rebuild_rows (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (H : X → Prop) :
    let T := thermal_rebuild_trace (PairedOutputs Q e o K L) H
    Equivalent Q (ContactLevel (thermal_rebuild_contact T)) →
    ∀ x y, SameRow Q x y ↔ ∀ u z, T x u z ↔ T y u z := by
  intro T same
  have send : ∀ {x y u z}, SameRow Q x y → T x u z → T y u z := by
    intro x y u z xy hit
    refine ⟨hit.1,?_⟩
    intro U uy uu
    let W := fun r => ∃ a, U a ∧ SameRow Q r a
    have move : ∀ {r s a b i}, SameRow Q r a → SameRow Q s b → K r s i → K a b i :=
      fun ra sb h => (kc _ _ _).mpr ((ac_move w ra sb am_refl).1 ((kc _ _ _).mp h))
    have matched : ∀ r, MatchedRows Q e o K L W r → MatchedRows Q e o K L U r := by
      rintro r ⟨ball,t,i,⟨a,ua,ta⟩,ti,ri⟩
      exact ⟨ball,a,i,ua,move ta ta ti,ri⟩
    rcases hit.2 W ⟨y,uy,xy⟩ ⟨u,uu,am_refl⟩ with
      ⟨r,s,⟨a,ua,ra⟩,⟨b,ub,sb⟩,h⟩|⟨r,s,mr,ms,h⟩
    · exact .inl ⟨a,b,ua,ub,move ra sb h⟩
    exact .inr ⟨r,s,matched r mr,matched s ms,h⟩
  intro x y
  constructor
  · exact fun xy _ _ => ⟨send xy,send (am_rev xy)⟩
  intro test r
  let A := thermal_rebuild_contact T
  have row : SameRow A x y := by
    intro u
    constructor
    · rintro ⟨b,h,only⟩
      exact ⟨b,(test u b).mp h,only⟩
    rintro ⟨b,h,only⟩
    exact ⟨b,(test u b).mpr h,only⟩
  apply (same x r).trans
  refine Iff.trans ?_ (same y r).symm
  constructor
  · rintro (⟨yes,h⟩|⟨no,b,n,zero,sum,h⟩)
    · exact .inl ⟨yes,(row r).mp h⟩
    exact .inr ⟨no,b,n,zero,sum,(row n).mp h⟩
  rintro (⟨yes,h⟩|⟨no,b,n,zero,sum,h⟩)
  · exact .inl ⟨yes,(row r).mpr h⟩
  exact .inr ⟨no,b,n,zero,sum,(row n).mpr h⟩

/-- Restrict even the inputs to the generated part. The restricted
operator still identifies compact contact on precisely that part. -/
theorem thermal_rebuild_within (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let F := PairedOutputs Q e o K L
    let H := ReachedRows Q e o K L
    let T := thermal_rebuild_trace F H
    let G := fun x y z => H x ∧ H y ∧ T x y z
    (∀ x y z, G x y z ↔ H x ∧ H y ∧
        ∀ U : X → Prop, (∀ t, U t → H t) → U x → U y → F U z) ∧
      (∀ x y, (H x ∧ H y ∧ Links K x y) ↔
        ∃ b, G x y b ∧ ∀ z, G b b z → ∀ a, (∃ i, G a a i) → G a a z) := by
  intro F H T G
  obtain ⟨unit,blank,links⟩ := thermal_rebuild_detect w ee kc lp
  have fixH := (thermal_pair_least w ee kc lp).2.1
  have present : ∀ a, H a → ∃ i, G a a i :=
    fun a ha => ⟨e,ha,ha,(unit e).mpr am_refl a⟩
  have ho := (thermal_reached_fixed w K L).1 o am_refl
  constructor
  · intro x y z
    constructor
    · exact fun h => ⟨h.1,h.2.1,fun U _ => h.2.2.2 U⟩
    rintro ⟨hx,hy,emit⟩
    refine ⟨hx,hy,(fixH z).mp (emit H (fun _ h => h) hx hy),?_⟩
    intro U ux uy
    exact thermal_pair_map Q e o K L (U':=fun t => U t ∧ H t)
      (fun _ h => h.1) z (emit _ (fun _ h => h.2) ⟨ux,hx⟩ ⟨uy,hy⟩)
  intro x y
  constructor
  · rintro ⟨hx,hy,edge⟩
    obtain ⟨b,h,only⟩ := (links x y).mpr edge
    refine ⟨b,⟨hx,hy,h⟩,?_⟩
    rintro z out a ⟨_,ha,_,_⟩
    exact ⟨ha,ha,only z out.2.2 a⟩
  rintro ⟨b,⟨hx,hy,h⟩,only⟩
  refine ⟨hx,hy,(links x y).mp ⟨b,h,?_⟩⟩
  intro z out
  have oz := (only z ⟨h.1,h.1,out⟩ o (present o ho)).2.2
  exact ((blank o).mpr am_refl).2 z oz

/-- Transfer the decoder along an arbitrary total correspondence. It may
identify repeated representatives. No level, unit or kernel is matched
in advance. -/
theorem thermal_rebuild_transport {Y : Type} {J : X → Y → Prop}
    {T : X → X → X → Prop} {V : Y → Y → Y → Prop}
    (left : ∀ x, ∃ y, J x y) (right : ∀ y, ∃ x, J x y)
    (carry : ir_carry J T V) :
    (∀ {i j}, J i j → ((∀ x, T x x i) ↔ ∀ y, V y y j)) ∧
    ∀ {x y u v}, J x u → J y v →
      (ContactLevel (thermal_rebuild_contact T) x y ↔
       ContactLevel (thermal_rebuild_contact V) u v) := by
  have common : ∀ {i j}, J i j → ((∀ x, T x x i) ↔ ∀ y, V y y j) := by
    intro i j ij
    constructor
    · intro all y
      obtain ⟨x,xy⟩ := right y
      exact (carry xy xy ij).mp (all x)
    intro all x
    obtain ⟨y,xy⟩ := left x
    exact (carry xy xy ij).mpr (all y)
  let A := thermal_rebuild_contact T
  let B := thermal_rebuild_contact V
  have link : ∀ {x y u v}, J x u → J y v → (A x y ↔ B u v) := by
    intro x y u v xu yv
    constructor
    · rintro ⟨b,hit,only⟩
      obtain ⟨c,bc⟩ := left b
      refine ⟨c,(carry xu yv bc).mp hit,?_⟩
      intro j out
      obtain ⟨i,ij⟩ := right j
      exact (common ij).mp (only i ((carry bc bc ij).mpr out))
    rintro ⟨c,hit,only⟩
    obtain ⟨b,bc⟩ := right c
    refine ⟨b,(carry xu yv bc).mpr hit,?_⟩
    intro i out
    obtain ⟨j,ij⟩ := left i
    exact (common ij).mpr (only j ((carry bc bc ij).mp out))
  have d : Bridge A B J := ⟨left,right,link⟩
  have loop : (∃ i, A i i) ↔ ∃ j, B j j := by
    constructor
    · rintro ⟨i,ii⟩
      obtain ⟨j,ij⟩ := left i
      exact ⟨j,(link ij ij).mp ii⟩
    rintro ⟨j,jj⟩
    obtain ⟨i,ij⟩ := right j
    exact ⟨i,(link ij ij).mpr jj⟩
  refine ⟨common,?_⟩
  intro x y u v xu yv
  constructor
  · rintro (⟨yes,h⟩|⟨no,o,n,zero,sum,h⟩)
    · exact .inl ⟨loop.mp yes,(link xu yv).mp h⟩
    obtain ⟨p,op⟩ := left o
    obtain ⟨m,nm⟩ := left n
    exact .inr ⟨fun yes => no (loop.mpr yes),p,m,(d.origin op).mp zero,
      (ir_carry_sum d yv nm op).mp sum,(link xu nm).mp h⟩
  rintro (⟨yes,h⟩|⟨no,p,m,zero,sum,h⟩)
  · exact .inl ⟨loop.mpr yes,(link xu yv).mpr h⟩
  obtain ⟨o,op⟩ := right p
  obtain ⟨n,nm⟩ := right m
  exact .inr ⟨fun yes => no (loop.mp yes),o,n,(d.origin op).mpr zero,
    (ir_carry_sum d yv nm op).mpr sum,(link xu nm).mpr h⟩

/-- In any presentation of the observed incidence, the same formulas
recover the two tables, including cells never returned by the history. -/
theorem thermal_rebuild_carry {T : X → X → X → Prop}
    (sol : rax_solution Q e K L)
    (readQ : Equivalent Q (ContactLevel (thermal_rebuild_contact T)))
    (unit : ∀ i, (∀ a, T a a i) ↔ SameRow Q e i) :
    ∀ (Y : Type) (V : Y → Y → Y → Prop) (J : X → Y → Prop),
      (∀ x, ∃ u, J x u) → (∀ u, ∃ x, J x u) → ir_carry J T V →
      let S := ContactLevel (thermal_rebuild_contact V)
      Bridge Q S J ∧
      ir_carry J K (fun u v r => ∃ j, (∀ t, V t t j) ∧ PathCompact S j u v r) ∧
      ir_carry J L (fun u v r => ∃ j, (∀ t, V t t j) ∧ PathPartner S j u v r) := by
  intro Y V J left right carry S
  obtain ⟨common,cells⟩ := thermal_rebuild_transport left right carry
  have d : Bridge Q S J := ⟨left,right,fun {x y _ _} xu yv =>
    (readQ x y).trans (cells xu yv)⟩
  have compare : ∀ j, (∀ t, V t t j) →
      ir_carry J K (PathCompact S j) ∧ ir_carry J L (PathPartner S j) := by
    intro j one
    obtain ⟨i,ij⟩ := right j
    have rebased := hs_rebase_solution sol ((unit i).mp ((common ij).mpr one))
    obtain ⟨o,f,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp rebased)
    obtain ⟨p,op⟩ := left o
    obtain ⟨g,fg⟩ := left f
    have moved := rw_across d ij op fg w
    exact ⟨fun {x y z _ _ _} xu yv zr => (k x y z).trans
      ((un_compact d ij op xu yv zr).trans (incidence_compact moved).symm),
      fun {x y z _ _ _} xu yv zr => (l x y z).trans
      ((un_partner d ij op xu yv zr).trans (incidence_partner moved).symm)⟩
  obtain ⟨j,ej⟩ := left e
  have one := (common ej).mp ((unit e).mpr am_refl)
  refine ⟨d,?_,?_⟩
  · intro x y z u v r xu yv zr
    exact ⟨fun h => ⟨j,one,((compare j one).1 xu yv zr).mp h⟩,
      fun ⟨i,hi,h⟩ => ((compare i hi).1 xu yv zr).mpr h⟩
  intro x y z u v r xu yv zr
  exact ⟨fun h => ⟨j,one,((compare j one).2 xu yv zr).mp h⟩,
    fun ⟨i,hi,h⟩ => ((compare i hi).2 xu yv zr).mpr h⟩

/-- All inputs are tested. Only outputs that occur in the unit-generated
history are retained. Neither the decoder nor its transport law is given a
name for a face, an origin, a unit or a stage. -/
theorem thermal_rebuild_from_datum (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L,
    Origin Q o ∧ rax_solution Q e K L ∧
    let F := PairedOutputs Q e o K L
    let H := ReachedRows Q e o K L
    let T := thermal_rebuild_trace F H
    let R := ContactLevel (thermal_rebuild_contact T)
    let G := fun x y z => H x ∧ H y ∧ T x y z
    let result :=
      -- The two constructions have the same union. The output support of T is exactly H.
      (∀ z, H z ↔ ∃ n U, PairedAfter Q e o K L n U ∧ U z) ∧
      (∀ z, H z ↔ ∃ x y, T x y z) ∧
      (∀ U z, (H z ∧ F U z) ↔ ∃ x y, U x ∧ U y ∧ T x y z) ∧
      (∀ n U, PairedAfter Q e o K L n U →
        ∀ z, F U z ↔ ∃ x y, U x ∧ U y ∧ T x y z) ∧
      -- Recognize the unit, the blank and compact contact by the pattern of incidences.
      (∀ i, (∀ a, T a a i) ↔ SameRow Q e i) ∧
      (∀ b, ((∃ x y, T x y b) ∧ ∀ z, T b b z → ∀ a, T a a z) ↔ SameRow Q o b) ∧
      Equivalent (thermal_rebuild_contact T) (Links K) ∧
      -- Normalize contact to recover Q, then recover every cell of both tables.
      Equivalent Q R ∧
      (∀ x y z, K x y z ↔ ∃ i, (∀ a, T a a i) ∧ PathCompact R i x y z) ∧
      (∀ x y z, L x y z ↔ ∃ i, (∀ a, T a a i) ∧ PathPartner R i x y z) ∧
      -- Check the original three datum clauses again on the reconstructed relation R.
      ((∃ x y, R x y) ∧
        (∀ x k t, R k t ↔ ∃ o d z, Origin R o ∧
          ActiveLink R x k d o ∧ ActiveLink R d o x z ∧ R t z) ∧
        (∀ e x, R e e → Contact.A R e x → ∃ T, (SameViews R T ∨ ∀ i j, ¬ T i j) ∧
          ∀ S, SameViews R S → ∀ a, Contact.A R e a →
            (S x a ↔ ReadThrough R T (ReadThrough R S T) e a))) ∧
      -- Compare indistinguishability of inputs before and after reconstruction.
      (∀ x y, SameRow Q x y ↔ ∀ u z, T x u z ↔ T y u z) ∧
      -- With inputs also confined to H, G recovers compact contact on H.
      ((∀ x y z, G x y z ↔ H x ∧ H y ∧
        ∀ U : X → Prop, (∀ t, U t → H t) → U x → U y → F U z) ∧
      (∀ x y, (H x ∧ H y ∧ Links K x y) ↔
        ∃ b, G x y b ∧ ∀ z, G b b z → ∀ a, (∃ i, G a a i) → G a a z)) ∧
      -- Allow any total correspondence in both directions preserving the observed triples.
      (∀ (Y : Type) (V : Y → Y → Y → Prop) (J : X → Y → Prop),
        (∀ x, ∃ u, J x u) → (∀ u, ∃ x, J x u) → ir_carry J T V →
        let S := ContactLevel (thermal_rebuild_contact V)
        Bridge Q S J ∧
        ir_carry J K (fun u v r => ∃ j, (∀ t, V t t j) ∧ PathCompact S j u v r) ∧
        ir_carry J L (fun u v r => ∃ j, (∀ t, V t t j) ∧ PathPartner S j u v r))
    result ∧ hs_member K L result := by
  obtain ⟨mark,all⟩ := polar_select given
  refine ⟨mark,?_⟩
  intro e ee
  have tables : ∃ K L, rax_solution Q e K L := ⟨_,_,(all e ee).1⟩
  obtain ⟨K,L,sol⟩ := tables
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,K,L,ra_origin w,sol,?_⟩
  intro F H T R G result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have context := thermal_rebuild_context Q e o K L H
  have fixH := (thermal_pair_least w ee kc lp).2.1
  have history := thermal_pair_union w ee kc lp
  have support : ∀ z, H z ↔ ∃ x y, T x y z := by
    intro z
    constructor
    · intro hz
      obtain ⟨x,y,_,_,hit⟩ := (context H z).mp ⟨hz,(fixH z).mpr hz⟩
      exact ⟨x,y,hit⟩
    exact fun ⟨_,_,hit⟩ => hit.1
  obtain ⟨unit,blank,links⟩ := thermal_rebuild_detect w ee kc lp
  have restart : rax_solution (thermal_rebuild_contact T) e K L :=
    (hs_input_faces sol).mpr (.inl links)
  obtain ⟨loop,again⟩ := axisread_level restart
  have same : Equivalent Q R := fun x y =>
    (unitrow_readback sol ee x y).trans (unitrow_readback again loop x y).symm
  have chosen : ∀ i, (∀ a, T a a i) → rax_solution R i K L := by
    intro i one
    have row := (unit i).mp one
    exact hs_rebase_solution again (fun z =>
      ((same e z).symm.trans (row z)).trans (same i z))
  have first := (incidence_equation again).2.2
  have one := (unit e).mpr am_refl
  refine ⟨history,support,context,?_,unit,?_,links,same,?_,?_,polar_recover again loop,
    thermal_rebuild_rows w kc H same,thermal_rebuild_within w ee kc lp,
    thermal_rebuild_carry sol same unit⟩
  · intro n U run z
    have within : ∀ t, U t → H t := fun t ut => (history t).mpr ⟨n,U,run,ut⟩
    exact ⟨fun hit => (context U z).mp
        ⟨(fixH z).mp (thermal_pair_map Q e o K L within z hit),hit⟩,
      fun hit => ((context U z).mpr hit).2⟩
  · intro b
    exact ⟨fun h => (blank b).mp ⟨(support b).mpr h.1,h.2⟩,
      fun ob => ⟨(support b).mp ((blank b).mpr ob).1,((blank b).mpr ob).2⟩⟩
  · intro x y z
    exact ⟨fun h => ⟨e,one,(first.1 x y z).mp h⟩,
      fun ⟨i,hi,h⟩ => ((incidence_equation (chosen i hi)).2.2.1 x y z).mpr h⟩
  intro x y z
  exact ⟨fun h => ⟨e,one,(first.2 x y z).mp h⟩,
    fun ⟨i,hi,h⟩ => ((incidence_equation (chosen i hi)).2.2.2 x y z).mpr h⟩

/-- The readback has a closed instance. -/
theorem thermal_rebuild_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      let T := thermal_rebuild_trace (PairedOutputs Q e o K L) (ReachedRows Q e o K L)
      let R := ContactLevel (thermal_rebuild_contact T)
      Equivalent Q R ∧
      (∀ x y z, K x y z ↔ ∃ i, (∀ a, T a a i) ∧ PathCompact R i x y z) ∧
      (∀ x y z, L x y z ↔ ∃ i, (∀ a, T a a i) ∧ PathPartner R i x y z) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,tables,⟨_,_,_,_,_,_,_,same,k,l,_⟩,_⟩ :=
    (thermal_rebuild_from_datum (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,zero,tables,same,k,l⟩

#print axioms thermal_rebuild_from_datum
#print axioms thermal_rebuild_witness

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
