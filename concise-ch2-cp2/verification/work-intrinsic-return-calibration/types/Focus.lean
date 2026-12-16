namespace Concise.Front.Scope
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveScope ConstructiveTreeChecker ConstructiveTraceChecker ConstructiveSoundness
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times Numeral)
open Growth Release Temperature
open Projective (Mark)
open Concise.NativeIncidenceDiagram.PencilMoves (zero_axis)

variable {X E : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o x y : X} {Γ : (E → X) → Prop}

open ContactsTest Fibres MotionTest ExtensionTest RealAxis
open NativeIncidenceDiagram (PointEncoded)
variable {i a b z : X} {U : X → X → Prop}

/-- Read the reciprocal endpoint directly by intersecting the constant tail.
    A true bit here need not have been exhibited globally. -/
theorem stopSample (h : Basis.Basic Q e f i) (m : Mobile Q e f i)
    (bits : Nat → Bool)
    (idx : Flow.Indexed Q e f i (fun n => ⟨1,0,refined (stopAt bits n)⟩) U)
    (samples : Readings.Samples Q e U) (fast : Flow.FastGraph Q e U)
    (unique : ∀ y, Intersects Q e U y → y=x)
    (sparse : ∀ n k, bits n = true → bits k = true → n=k)
    {n : Nat} (hit : bits n = true) :
    PointEncoded Q e f i ⟨1,0,refined n⟩ x := by
  have yes : bits (stopAt bits n) = true := (stop_cases bits n).elim
    (fun eq => (congrArg bits eq).trans hit) id
  have freeze := sparse _ _ yes hit
  obtain ⟨j,nj⟩ := h.number n
  have mj := (Basis.mark_iff_numeral h _).mpr ⟨_,nj⟩
  obtain ⟨v,val⟩ := samples j mj
  have cv : PointEncoded Q e f i ⟨1,0,refined (stopAt bits n)⟩ v := (idx nj v).mp val
  have ev : Flow.End Q e U v := by
    intro _ _
    refine ⟨j,mj,?_⟩
    intro k mk jk u hu
    obtain ⟨l,nk⟩ := (Basis.mark_iff_numeral h _).mp mk
    have cu : PointEncoded Q e f i ⟨1,0,refined (stopAt bits l)⟩ u := (idx nk u).mp hu
    rw [stop_fixed yes ((Basis.later_iff h nj nk).mp jk)] at cu
    exact .inl (Basis.view_single h (Basis.sound h cu) (Basis.sound h cv))
  have eq := unique v (Repeat.samples_intersection m samples fast ev)
  rw [freeze,eq] at cv
  exact cv

theorem scale32 (n : Nat) : (refined n).succ = (n+1)*32 := by
  have twice (j : Nat) : (j.succ+j).succ = j.succ*2 := (Nat.mul_two j.succ).symm
  unfold refined
  dsimp only
  rw [twice,twice,twice,twice,twice]
  have two (k : Nat) : (n+1)*k*2 = (n+1)*(k*2) := by rw [Nat.mul_two,Nat.mul_two,Nat.mul_add]
  rw [two,two,two,two]

/-- The reciprocal of the limit is a full scalar. Strip off the scale even
    before exhibiting an index. -/
theorem decodeRadius (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (anc : Anchor Q e) (m : Mobile Q e f i)
    (bits : Nat → Bool)
    (idx : Flow.Indexed Q e f i (fun n => ⟨1,0,refined (stopAt bits n)⟩) U)
    (samples : Readings.Samples Q e U) (fast : Flow.FastGraph Q e U)
    (rx : Radial Q e x) (unique : ∀ y, Intersects Q e U y → y=x)
    (sparse : ∀ n k, bits n = true → bits k = true → n=k)
    (live : ¬ ∀ n, bits n = false) :
    ∃ a, Radial Q e a ∧ ∀ n, bits n = true → Numeral Q e f n a := by
  have nx : ¬ Origin Q x := fun z =>
    live ((Repeat.frozen_zero h p m bits idx samples fast unique).mp z)
  obtain ⟨v,rv,_,_,_,only⟩ := p.two_sided_inverse rx nx
  obtain ⟨k,nk,mk,_⟩ := index_value p 32
  obtain ⟨u,ru,_,div⟩ := p.divide_right mk.radial (index_positive p anc nk (by decide)).2 rv
  have op := Seed.moves p.incidence p.moves
  obtain ⟨a,add⟩ := op.solve p.origin (a:=e) (.inl rfl) ru
  refine ⟨a,((p.incidence.projective_plus p.moves _ _ _).mpr add).2.1,?_⟩
  intro n yes
  have enc := stopSample h m bits idx samples fast unique sparse yes
  obtain ⟨j,nj⟩ := h.number (refined n)
  obtain ⟨w,inc,inv⟩ := Repeat.code_radius h m nj enc
  have nw : Numeral Q e f (refined n).succ w := ⟨j,nj,(m.panel.plus_iff _ _ _).mp inc⟩
  have wv := only w (.inr ((m.panel.inverse_iff _ _).mp inv))
  rw [scale32,wv] at nw
  obtain ⟨t,⟨b,nb,plus⟩,mt,_⟩ := index_value p (n+1)
  obtain ⟨s,prod⟩ := p.product mt.radial mk.radial
  have ns := History.index_product p (show Numeral Q e f (n+1) t from ⟨b,nb,plus⟩) nk prod
  obtain ⟨_,_,_,pin⟩ := index_value p ((n+1)*32)
  have sv := (pin _ ns).trans (pin _ nw).symm
  have tu := div t (sv ▸ prod)
  exact op.cancel p.origin (op.commute p.origin (tu ▸ plus)) add ▸ nb

theorem descendNumber (p : Spine Q e f o)
    {t : Flag Q e f} (sp : Spine (FlagPlane Q e f) (east p) (north p) t)
    {j : Flag Q e f} {n : Nat}
    (v : Numeral (FlagPlane Q e f) (east p) (north p) n j) :
    Numeral Q e f n j.point := by
  induction n generalizing j with
  | zero => exact ((flag_lift p).origin j).mp v
  | succ n ih =>
    obtain ⟨k,nk,step⟩ := v
    have pass := lift_step_iff (flag_lift p) p (ae:=east p) rfl k j
    exact ⟨k.point,ih nk,(p.incidence.projective_plus p.moves _ _ _).mp
      (pass.mp ((sp.incidence.projective_plus sp.moves _ _ _).mpr step))⟩

/-- The already defined reproduction law constructs an actual point at
    which every positive index must be read, without first finding one. -/
theorem reproducedIndex (law : Repeat.Law K e f o) (bits : Nat → Bool)
    (sparse : ∀ n k, bits n = true → bits k = true → n=k)
    (live : ¬ ∀ n, bits n = false) :
    ∃ x, Radial (Links K) e x ∧ ∀ n, bits n = true → Numeral (Links K) e f n x := by
  obtain ⟨r,h,_⟩ := (Repeat.criterion K).mp law
  have d := r.source.diagonal.tests
  have g := d.1.geometry.spine
  have df := flag_tests d
  have m := twin_mobile df (flag_twin d)
  obtain ⟨_,s⟩ := Repeat.has_script h
  obtain ⟨⟨j,gj,_⟩,_,_⟩ := Driven.script_lift d s
  have turn := (generator_iff m).mp gj
  have geom := df.1.geometry
  have b : Basis.Basic (FlagPlane (Links K) e f) (east g) (north g) j :=
    ⟨turn.panel,turn.panel.no_return (Polar.clean geom.spine geom.anchor),turn.turn⟩
  have mobile := on_turn m turn
  obtain ⟨V,pr,ind⟩ := Basis.trace_of_stream b (fun n => ⟨1,0,refined (stopAt bits n)⟩)
  have fast := Repeat.frozen_fast b geom.spine geom.anchor mobile bits ind
  obtain ⟨_,sc,eq⟩ := Driven.script_down d gj pr fast
  obtain ⟨z,hz,_⟩ := Repeat.hits law sc
  obtain ⟨u,rfl⟩ := (flag_lift g).onto z
  have sep := (unit_alone_iff d).mp ((germ_iff r).mp (Repeat.regular r h))
  have hu := Common.flag_hit df m sep gj pr fast ((eq u).mpr hz)
  obtain ⟨a,ra,n⟩ := decodeRadius b geom.spine geom.anchor mobile bits ind
    (Readings.printed_samples b pr) fast hu.1 hu.2 sparse live
  exact ⟨a.point,((flag_lift g).radial_iff (k:=east g) (.inl rfl) a).mp ra,
    fun i hit => descendNumber g geom.spine (n i hit)⟩

theorem everyMarkGenerated (r : ReturnsAt K e f o) (m : Mark (Links K) e x) :
    Range.Generated K x := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨s,cross⟩ := Release.crosses r m
  have full := datum_full r.datum
  obtain ⟨L,l,_⟩ := MatchesAll.member full (r.1.1 o)
  obtain ⟨y,sy,lt,sq⟩ := cross (Growth.Stage K) ⟨o,p.origin⟩
    (fun _ a b sa out => Or.inr ⟨a,a,sa,sa,(MatchesAll.same full l a a b).mpr (out L l)⟩)
  exact ⟨s,y,sy,(Range.cone_iff r (Growth.nonnegative p anc m) sq).mpr
    ((norm_test p anc _ _).mp lt.1)⟩

theorem splitAxis (p : Spine Q e f o) (a : Radial Q e x) (b : Radial Q e y) :
    x=y ∨ x≠y := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨d,hd⟩ := op.solve p.origin a b
  rcases p.split ((p.incidence.projective_plus p.moves _ _ _).mpr hd).2.1 with hz|hn
  · exact .inl (op.single p.origin (op.plus_zero a hz) hd)
  exact .inr (fun eq => hn ((op.cancel p.origin (op.plus_zero a p.origin) (eq.symm ▸ hd)) ▸ p.origin))


/-- A finite initial segment of the axis recognizes its own marks. This
    only decides one point at a time. -/
theorem prefixMark (p : Spine Q e f o) (rx : Radial Q e x) (B : Nat) :
    Mark Q e x ∨ ∀ n, n ≤ B → ¬ Numeral Q e f n x := by
  induction B with
  | zero =>
    rcases p.split rx with z|nz
    · exact .inl (Mark.zero z)
    right
    intro n h
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact nz
  | succ B ih =>
    rcases ih with m|no
    · exact .inl m
    obtain ⟨u,_,m,pin⟩ := index_value p (B+1)
    rcases splitAxis p rx m.radial with eq|ne
    · exact .inl (eq.symm ▸ m)
    right
    intro n h
    rcases Nat.eq_or_lt_of_le h with rfl|lt
    · exact fun num => ne (pin x num)
    exact no n (Nat.le_of_lt_succ lt)

/-- The original least fixed state recognizes the mark predicate on its
    whole axis, without any completeness hypothesis. -/
theorem generatedDecides (r : ReturnsAt K e f o) (rx : Radial (Links K) e x)
    (gx : Range.Generated K x) :
    Mark (Links K) e x ∨ ¬ Mark (Links K) e x := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨j,y,sy,xy⟩ := gx
  obtain ⟨_,_,top⟩ := History.stage_max r j
  have my := (top y sy).1
  obtain ⟨B,ny⟩ := markedIndex p my
  rcases prefixMark p rx B with m|no
  · exact .inl m
  right
  intro m
  obtain ⟨n,nx⟩ := markedIndex p m
  have le := (Range.cone_iff r (Growth.nonnegative p anc m) (Growth.nonnegative p anc my)).mp xy
  exact no n (Nat.le_of_not_gt fun gt =>
    ((index_order p anc ny nx).mpr gt).2 (norm_antisymm p (index_le p anc ny nx (Nat.le_of_lt gt)) le)) nx

theorem testAtMark (r : ReturnsAt K e f o) (m : Mark (Links K) e x)
    {P : X → Prop} (reg : axial (Links K) e f o P) : P x ∨ ¬ P x := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨φ,row,eq⟩ := axialToRow p anc reg
  obtain ⟨n,num⟩ := markedIndex p m
  have iff := (scFin_eval_iff row (Function.update (fun _ => 0) 0 n)).trans (eq _ _ num).symm
  by_cases yes : scFin_eval (Function.update (fun _ => 0) 0 n) φ = true
  · exact .inl (iff.mp yes)
  exact .inr (fun h => yes (iff.mpr h))

/-- No ambiguity in the position of the possible mark. Its existence as
    an actual axis point is separate from membership in the marked set. -/
def focus (Q : X → X → Prop) (e : X) (P : X → Prop) (x : X) : Prop :=
  Radial Q e x ∧ ¬ ¬ (Mark Q e x ∧ P x)

theorem oneFocus (p : Spine Q e f o) {P : X → Prop} (u : isolatedMark Q e P)
    (a : focus Q e P x) (b : focus Q e P y) : x=y := by
  rcases splitAxis p a.1 b.1 with eq|ne
  · exact eq
  exact (a.2 fun h => b.2 fun k => ne (u x y h.1 k.1 h.2 k.2)).elim

/-- Positive membership of this one point in the least radial fixed state
    is precisely what is needed to read the selection. -/
theorem readFocus (r : ReturnsAt K e f o) {P : X → Prop}
    (reg : axial (Links K) e f o P) (a : focus (Links K) e P x) :
    Range.Generated K x ↔ Mark (Links K) e x ∧ P x := by
  constructor
  · intro got
    have m := (generatedDecides r a.1 got).resolve_right (fun no => a.2 fun h => no h.1)
    exact ⟨m,(testAtMark r m reg).resolve_right (fun no => a.2 fun h => no h.2)⟩
  exact fun h => everyMarkGenerated r h.1

theorem fixedFocus (r : ReturnsAt K e f o) {P : X → Prop}
    (reg : axial (Links K) e f o P) (a : focus (Links K) e P x) :
    (∀ S, Range.Fixed K S → S x) ↔ Mark (Links K) e x ∧ P x :=
  (Range.generated_iff r).symm.trans (readFocus r reg a)

theorem focusDense (r : ReturnsAt K e f o) {P S : X → Prop}
    (a : focus (Links K) e P x) (fix : Range.Fixed K S) : ¬ ¬ S x :=
  fun no => a.2 fun h => no ((Range.generated_iff r).mp (everyMarkGenerated r h.1) S fix)

theorem focusOfBits (r : ReturnsAt K e f o)
    {P : X → Prop} (reg : axial (Links K) e f o P) (u : isolatedMark (Links K) e P)
    (live : ¬ ∀ x, Mark (Links K) e x → ¬P x) :
    ∃ bits : Nat → Bool, (∀ n k, bits n = true → bits k = true → n=k) ∧
      (¬ ∀ n, bits n = false) ∧
      ∀ x, Radial (Links K) e x → (∀ n, bits n = true → Numeral (Links K) e f n x) →
        focus (Links K) e P x := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨φ,row,eq⟩ := axialToRow p anc reg
  let b := fun n => scFin_eval (Function.update (fun _ => 0) 0 n) φ
  have test (n : Nat) (x : X) (num : Numeral (Links K) e f n x) :
      b n = true ↔ P x := (scFin_eval_iff row _).trans (eq _ _ num).symm
  refine ⟨b,?_,?_,?_⟩
  · intro n k hn hk
    obtain ⟨x,nx,mx,_⟩ := index_value p n
    obtain ⟨y,ny,my,_⟩ := index_value p k
    have pin := u _ _ mx my ((test n x nx).mp hn) ((test k y ny).mp hk)
    have ne : ¬ NormLess (Links K) e x y := fun lt => lt.2 pin
    have en : ¬ NormLess (Links K) e y x := fun lt => lt.2 pin.symm
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun lt => en ((index_order p anc ny nx).mpr lt)))
      (Nat.le_of_not_gt (fun lt => ne ((index_order p anc nx ny).mpr lt)))
  · intro no
    apply live
    intro x m px
    obtain ⟨n,num⟩ := markedIndex p m
    exact Bool.noConfusion ((no n).symm.trans ((test n x num).mpr px))
  intro x rx hits
  refine ⟨rx,fun no => live ?_⟩
  intro y m py
  obtain ⟨n,num⟩ := markedIndex p m
  have yes := (test n y num).mpr py
  exact no ⟨indexMark p (hits n yes),(test n x (hits n yes)).mp yes⟩

/-- Script reproduction supplies a unique position for the whole region,
    even if the mark at that position has not yet been recovered. -/
theorem reproducedFocus (law : Repeat.Law K e f o) {P : X → Prop}
    (reg : axial (Links K) e f o P) (u : isolatedMark (Links K) e P)
    (live : ¬ ∀ x, Mark (Links K) e x → ¬P x) :
    ∃ x, focus (Links K) e P x ∧ (∀ y, focus (Links K) e P y → y=x) ∧
      ∀ S, Range.Fixed K S → ¬ ¬ S x := by
  have r := ((Repeat.criterion _).mp law).1
  obtain ⟨b,s,t,read⟩ := focusOfBits r reg u live
  obtain ⟨x,rx,tests⟩ := reproducedIndex law b s t
  have a := read x rx tests
  exact ⟨x,a,fun _ b => oneFocus r.spine u b a,fun _ fix => focusDense r a fix⟩

/-- On these positions alone all radial fixed states agree. This compares
    a pair of states. No bound, mark witness or recurrence is requested. -/
def sameFocus (K : X → X → X → Prop) (e f o : X) : Prop :=
  ∀ P, axial (Links K) e f o P → isolatedMark (Links K) e P →
    ∀ x, focus (Links K) e P x →
      ∀ S T, Range.Fixed K S → Range.Fixed K T → (S x ↔ T x)

def positions (Q : X → X → Prop) (e f o : X) : Prop :=
  ∀ P, axial Q e f o P → isolatedMark Q e P →
    (¬ ∀ x, Mark Q e x → ¬P x) → ∃ x, focus Q e P x

/-- The two tasks separate on an ordinary returning chart. -/
theorem positionExact (r : ReturnsAt K e f o) :
    scOne_complete ↔ positions (Links K) e f o ∧ sameFocus K e f o := by
  refine (regionExact r).trans ?_
  constructor
  · intro law
    constructor
    · intro P reg u live
      obtain ⟨x,m,h⟩ := law P reg u live
      exact ⟨x,m.radial,fun no => no ⟨m,h⟩⟩
    intro P reg u x a S T s t
    obtain ⟨y,m,h⟩ := law P reg u (fun empty => a.2 (fun p => empty _ p.1 p.2))
    have b : focus (Links K) e P y := ⟨m.radial,fun no => no ⟨m,h⟩⟩
    have g := (Range.generated_iff r).mp (everyMarkGenerated r m)
    obtain rfl := oneFocus r.spine u a b
    exact ⟨fun _ => g T t,fun _ => g S s⟩
  rintro ⟨points,same⟩ P reg u live
  obtain ⟨x,a⟩ := points P reg u live
  have gx := (same P reg u x a _ _ (Range.full r) (Range.generated_fixed r)).mp trivial
  exact ⟨x,(readFocus r reg a).mp gx⟩

/-- Under script reproduction there is just one task left. -/
theorem focusExact (law : Repeat.Law K e f o) :
    scOne_complete ↔ sameFocus K e f o := by
  refine (positionExact ((Repeat.criterion _).mp law).1).trans ⟨And.right,fun same => ⟨?_,same⟩⟩
  intro P reg u live
  obtain ⟨x,a,_⟩ := reproducedFocus law reg u live
  exact ⟨x,a⟩

theorem focusRecurrence (law : Repeat.Law K e f o) :
    recurrenceLaw (Links K) e f o ↔ sameFocus K e f o :=
  (recurrenceExact ((Repeat.criterion _).mp law).1).symm.trans (focusExact law)

theorem focusReturn (law : Repeat.Law K e f o) :
    scOne_return ↔ sameFocus K e f o :=
  scOne_return_exact.symm.trans (focusExact law)

end Concise.Front.Scope
