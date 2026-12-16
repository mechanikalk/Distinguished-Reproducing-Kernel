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
variable {i a b z t u v q : X}
open ContactsTest
open Concise.NativeIncidenceDiagram.PencilMoves (product_axis)

/-- Common polar of a set of marked points. There is no restriction on z. -/
def polarSet (Q : X → X → Prop) (e : X) (P : X → Prop) (z : X) : Prop :=
  ∀ x, Mark Q e x → P x → Q x z

/-- All pairs, including repeated points, admit a common contact. -/
def pairwiseMeet (Q : X → X → Prop) (e : X) (P : X → Prop) : Prop :=
  ∀ x y, Mark Q e x → Mark Q e y → P x → P y → ∃ z, Q x z ∧ Q y z

/-- A family of marked polar hyperplanes has a common point whenever its
    polar is proper and each pair intersects. -/
def meets (Q : X → X → Prop) (e f o : X) : Prop :=
  ∀ P, axial Q e f o P → pairwiseMeet Q e P →
    (¬ ∀ z, polarSet Q e P z) → ∃ z, polarSet Q e P z

theorem touches (p : Spine Q e f o) (anc : Anchor Q e)
    (rx : Radial Q e x) (live : ¬ Origin Q x) :
    ∃ z, Radial Q e z ∧ Q x z := by
  obtain ⟨u,ru,_,inv,_,_⟩ := p.two_sided_inverse rx live
  have op := Seed.moves p.incidence p.moves
  obtain ⟨t,opp⟩ := op.solve p.origin ru (zero_axis p.origin)
  have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr opp).2.1
  obtain ⟨z,ad⟩ := adjoint_exists p rt
  obtain ⟨v,prod⟩ := p.product rx rt
  have neg := p.left_dist opp inv prod (p.times_zero_right rx)
  exact ⟨z,ad.1,(pair_hit p (line_pair p rx (ad.reverse p) prod)).mpr
    ((anchor_edge p.incidence p.moves anc (product_axis prod)).mpr ⟨o,p.origin,neg⟩)⟩

/-- Every column of the full chart either misses the axis or determines
    an actual point on the axis. Even the probe may be off the axis. -/
theorem columnCases (p : Spine Q e f o) (anc : Anchor Q e) (z : X) :
    (∀ x, Radial Q e x → ¬ Q x z) ∨ ∃ x, Radial Q e x ∧ Q x z := by
  obtain ⟨a,ra,s⟩ := p.read z
  rcases p.split ra with zero|nz
  · exact .inl fun x rx hit => zero x ((s x rx).mpr (p.symmetric hit))
  obtain ⟨x,rx,hit⟩ := touches p anc ra nz
  exact .inr ⟨x,rx,p.symmetric ((s _ rx).mp hit)⟩

variable {P S : X → Prop}

theorem polarProper (p : Spine Q e f o) :
    (¬ ∀ z, polarSet Q e P z) ↔ ¬ ∀ x, Mark Q e x → ¬ P x :=
  ⟨fun no empty => no fun _ x mx px => (empty x mx px).elim,
    fun yes full => yes fun x mx px => p.origin _ (p.symmetric (full o x mx px))⟩

theorem pairIsolated (p : Spine Q e f o) (h : pairwiseMeet Q e P) :
    isolatedMark Q e P := by
  intro x y mx my px py
  obtain ⟨z,xz,yz⟩ := h x y mx my px py
  exact print_neighbour p mx.radial my.radial xz yz

theorem pairCharacter (p : Spine Q e f o) (anc : Anchor Q e) :
    pairwiseMeet Q e P ↔ isolatedMark Q e P ∧ ¬ P o := by
  constructor
  · intro h
    refine ⟨pairIsolated p h,fun mem => ?_⟩
    have mo := Mark.zero (e:=e) p.origin
    obtain ⟨z,hit,_⟩ := h o o mo mo mem mem
    exact p.origin z hit
  rintro ⟨u,no⟩ x y mx my px py
  obtain rfl := u x y mx my px py
  obtain ⟨z,_,hit⟩ := touches p anc mx.radial (fun zero => no (p.pin zero ▸ px))
  exact ⟨z,hit,hit⟩

theorem throughMember (p : Spine Q e f o) (h : pairwiseMeet Q e P)
    (m : Mark Q e x) (px : P x) :
    ∃ z, polarSet Q e P z := by
  obtain ⟨z,xz,_⟩ := h x x m m px px
  exact ⟨z,fun y my py => pairIsolated p h x y m my px py ▸ xz⟩

/-- Double polarity recovers each marked entry before finding a single
    point of the polar. -/
theorem doublePolar (r : ReturnsAt K e f o)
    (reg : axial (Links K) e f o P) (h : pairwiseMeet (Links K) e P)
    (m : Mark (Links K) e x) :
    (∀ z, polarSet (Links K) e P z → Links K x z) ↔ P x := by
  refine ⟨fun pred => (testAtMark r m reg).resolve_right ?_,fun px z hit => hit x m px⟩
  intro no
  have p := r.spine
  have empty : ∀ y, Mark (Links K) e y → ¬ P y := by
    intro y n py
    obtain ⟨z,hit⟩ := throughMember p h n py
    have eq := print_neighbour p n.radial m.radial (hit y n py) (pred z hit)
    exact no (eq ▸ py)
  exact p.origin x (p.symmetric (pred o fun y n py => (empty y n py).elim))

/-- A positive finite observation already supplies a global common
    point. Otherwise the entire batch imposes no restrictions. -/
theorem finiteAlternative (r : ReturnsAt K e f o)
    (reg : axial (Links K) e f o P) (h : pairwiseMeet (Links K) e P)
    (batch : Batch S) (marks : ∀ x, S x → Mark (Links K) e x) :
    (∃ z, polarSet (Links K) e P z) ∨ ∀ x, S x → ¬ P x := by
  obtain ⟨U,fu,eq⟩ := batch
  have go : (∀ x, U x → Mark (Links K) e x) →
      (∃ z, polarSet (Links K) e P z) ∨ ∀ x, U x → ¬ P x := by
    refine fu (fun T => (∀ x, T x → Mark (Links K) e x) →
      (∃ z, polarSet (Links K) e P z) ∨ ∀ x, T x → ¬ P x) ?_ ?_
    · exact fun _ => .inr fun _ bad => bad.elim
    intro T x prev m
    have mx := m x (.inr rfl)
    rcases testAtMark r mx reg with px|no
    · exact .inl (throughMember r.spine h mx px)
    rcases prev (fun y my => m y (.inl my)) with hit|empty
    · exact .inl hit
    right
    rintro y (sy|rfl)
    · exact empty y sy
    exact no
  exact (go (fun x hx => marks x ((eq x).mpr hx))).imp id fun no x sx => no x ((eq x).mp sx)

theorem finiteIntersection (r : ReturnsAt K e f o)
    (reg : axial (Links K) e f o P) (h : pairwiseMeet (Links K) e P)
    (batch : Batch S) (marks : ∀ x, S x → Mark (Links K) e x) :
    ∃ z, ∀ x, S x → P x → Links K x z := by
  rcases finiteAlternative r reg h batch marks with ⟨z,hit⟩|empty
  · exact ⟨z,fun x sx => hit x (marks x sx)⟩
  exact ⟨o,fun x sx px => (empty x sx px).elim⟩

theorem polarNonvoid (p : Spine Q e f o) (h : pairwiseMeet Q e P) :
    ¬ ¬ ∃ z, polarSet Q e P z := by
  intro no
  exact no ⟨o,fun _ m px => (no (throughMember p h m px)).elim⟩

/-- Any common contact with a proper polar determines the position of
    the selection. A projection argument handles arbitrary witnesses. -/
theorem positionFromContact (r : ReturnsAt K e f o)
    (proper : ¬ ∀ z, polarSet (Links K) e P z) (hit : polarSet (Links K) e P z) :
    ∃ x, focus (Links K) e P x ∧ Links K x z := by
  obtain ⟨p,anc,_⟩ := geometry r
  have live := (polarProper p).mp proper
  rcases columnCases p anc z with miss|⟨x,rx,xz⟩
  · exact (live fun y my py => miss y my.radial (hit y my py)).elim
  refine ⟨x,⟨rx,fun no => live ?_⟩,xz⟩
  intro y my py
  obtain rfl := print_neighbour p my.radial rx (hit y my py) xz
  exact no ⟨my,py⟩

theorem contactFromPosition (r : ReturnsAt K e f o) (h : pairwiseMeet (Links K) e P)
    (a : focus (Links K) e P x) :
    ∃ z, Radial (Links K) e z ∧ polarSet (Links K) e P z := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨u,no⟩ := (pairCharacter p anc).mp h
  have live : ¬ Origin (Links K) x := fun zer => a.2 fun g => no (p.pin zer ▸ g.2)
  obtain ⟨z,rz,xz⟩ := touches p anc a.1 live
  exact ⟨z,rz,fun y my py => oneFocus p u a ⟨my.radial,fun miss => miss ⟨my,py⟩⟩ ▸ xz⟩

theorem meetsPositions (r : ReturnsAt K e f o) :
    meets (Links K) e f o ↔ positions (Links K) e f o := by
  obtain ⟨p,anc,_⟩ := geometry r
  constructor
  · intro all P reg u live
    have mo := Mark.zero (e:=e) p.origin
    rcases testAtMark r mo reg with member|no
    · exact ⟨o,mo.radial,fun bad => bad ⟨mo,member⟩⟩
    have prop := (polarProper p).mpr live
    obtain ⟨z,hit⟩ := all P reg ((pairCharacter p anc).mpr ⟨u,no⟩) prop
    obtain ⟨x,a,_⟩ := positionFromContact r prop hit
    exact ⟨x,a⟩
  intro all P reg h proper
  obtain ⟨x,a⟩ := all P reg (pairIsolated p h) ((polarProper p).mp proper)
  obtain ⟨z,_,hit⟩ := contactFromPosition r h a
  exact ⟨z,hit⟩

/-- The proper polar can be tested at every point of a radially unique
    chart. The argument tests one column and at most one region entry. -/
theorem decidePolar (r : ReturnsAt K e f o) (unique : Range.Unique K)
    (reg : axial (Links K) e f o P) (h : pairwiseMeet (Links K) e P)
    (proper : ¬ ∀ z, polarSet (Links K) e P z) (z : X) :
    polarSet (Links K) e P z ∨ ¬ polarSet (Links K) e P z := by
  obtain ⟨p,anc,_⟩ := geometry r
  have find (hit : polarSet (Links K) e P z) :
      ∃ y, Mark (Links K) e y ∧ P y ∧ Links K y z := by
    obtain ⟨y,a,yz⟩ := positionFromContact r proper hit
    obtain ⟨m,py⟩ := (readFocus r reg a).mp ((Range.unique_iff r).mp unique y)
    exact ⟨y,m,py,yz⟩
  rcases columnCases p anc z with miss|⟨x,rx,xz⟩
  · right
    intro hit
    obtain ⟨y,m,_,yz⟩ := find hit
    exact miss y m.radial yz
  have forced (hit : polarSet (Links K) e P z) : Mark (Links K) e x ∧ P x := by
    obtain ⟨y,m,py,yz⟩ := find hit
    obtain rfl := print_neighbour p rx m.radial xz yz
    exact ⟨m,py⟩
  rcases generatedDecides r rx ((Range.unique_iff r).mp unique x) with m|no
  · rcases testAtMark r m reg with px|no
    · exact .inl fun y my py => pairIsolated p h _ _ m my px py ▸ xz
    exact .inr fun hit => no (forced hit).2
  exact .inr fun hit => no (forced hit).1

/-- Uniqueness supplies the fixed-state half without any use of scripts. -/
theorem uniqueAgreement (r : ReturnsAt K e f o) (unique : Range.Unique K) :
    sameFocus K e f o := fun _ _ _ x _ _ _ a b => unique _ _ a b x

theorem intersectionExact (r : ReturnsAt K e f o) (unique : Range.Unique K) :
    scOne_complete ↔ meets (Links K) e f o :=
  (positionExact r).trans ((show (positions (Links K) e f o ∧ sameFocus K e f o) ↔
    positions (Links K) e f o from
      ⟨And.left,fun pos => ⟨pos,uniqueAgreement r unique⟩⟩).trans (meetsPositions r).symm)

/-- Reproduction supplies a contact, with no bound or fixed-state
    uniqueness premise. Even a possibly empty family is allowed. -/
theorem reproducedIntersection (law : Repeat.Law K e f o)
    (reg : axial (Links K) e f o P) (h : pairwiseMeet (Links K) e P) :
    ∃ z, Radial (Links K) e z ∧ polarSet (Links K) e P z := by
  have r := ((Repeat.criterion K).mp law).1
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨φ,row,eq⟩ := axialToRow p anc reg
  let b := fun n => scFin_eval (Function.update (fun _ => 0) 0 n) φ
  have test (n : Nat) (x : X) (num : Numeral (Links K) e f n x) :
      b n = true ↔ P x := (scFin_eval_iff row _).trans (eq _ _ num).symm
  rcases Repeat.obstruction law b with zero|active
  · refine ⟨o,zero_axis p.origin,fun x m px => ?_⟩
    obtain ⟨n,num⟩ := markedIndex p m
    exact (Bool.noConfusion ((zero n).symm.trans ((test n x num).mpr px)))
  have live : ¬ ∀ x, Mark (Links K) e x → ¬P x := by
    intro empty
    apply active
    intro n
    cases yes : b n with
    | false => rfl
    | true =>
      obtain ⟨x,num,m,_⟩ := index_value p n
      exact (empty x m ((test n x num).mp yes)).elim
  obtain ⟨_,a,_⟩ := reproducedFocus law reg (pairIsolated p h) live
  exact contactFromPosition r h a

theorem reproducedMeets (law : Repeat.Law K e f o) :
    meets (Links K) e f o := by
  intro P reg h _
  obtain ⟨z,_,hit⟩ := reproducedIntersection law reg h
  exact ⟨z,hit⟩

/-- The conjunction on the same chart constructs proof data. -/
def combinedSelector (law : Repeat.Law K e f o) (unique : Range.Unique K) :
    scOne_selector := scOne_produce
      ((intersectionExact ((Repeat.criterion K).mp law).1 unique).mpr (reproducedMeets law))

theorem combinedStrength (law : Repeat.Law K e f o) :
    Range.Early K (Range.Unique K) ↔ ∀ b, representedRow (Links K) e f o b := by
  have r := ((Repeat.criterion K).mp law).1
  refine (ScriptLimit.early_search law).trans (Iff.trans ?_ (chartAll r).symm)
  constructor
  · intro all b
    exact (all b).imp (fun never ⟨n,yes⟩ => Bool.noConfusion ((never n).symm.trans yes)) id
  intro all b
  rcases all b with no|yes
  · left
    intro n
    cases hit : b n with
    | false => rfl
    | true => exact (no ⟨n,hit⟩).elim
  exact .inr yes

theorem earlySelector (law : Repeat.Law K e f o) (record : Range.Early K (Range.Unique K)) :
    Nonempty scOne_selector := by
  have mp := (ScriptLimit.early_markov law).mp record
  have h : scOne_complete := scOne_search.mpr fun i φ _ _ => mp
    (fun n => scFin_eval (Function.update (fun _ => 0) i n) φ)
  exact ⟨scOne_produce h⟩


/-- Compare with dropping generation by axial regions. Every bit stream
    gives a pairwise-intersecting family indexed by its first positive bit. -/
def firstPolars (Q : X → X → Prop) (e f : X) (b : Nat → Bool) (x : X) : Prop :=
  ∃ n, Numeral Q e f (n+1) x ∧ scOne_first (fun i => b i=true) n

theorem allPairs (r : ReturnsAt K e f o) (b : Nat → Bool) :
    pairwiseMeet (Links K) e (firstPolars (Links K) e f b) := by
  obtain ⟨p,anc,_⟩ := geometry r
  apply (pairCharacter p anc).mpr
  constructor
  · rintro x y _ _ ⟨j,nx,u⟩ ⟨k,ny,v⟩
    obtain rfl := scOne_only u v
    obtain ⟨_,_,_,pin⟩ := index_value p (j+1)
    exact (pin _ nx).trans (pin _ ny).symm
  rintro ⟨n,num,_⟩
  exact (index_positive p anc num (Nat.succ_pos n)).2 p.origin

theorem fullProper (r : ReturnsAt K e f o) (b : Nat → Bool) :
    (∀ z, polarSet (Links K) e (firstPolars (Links K) e f b) z) ↔
    ¬ ∃ n, b n=true := by
  have p := r.spine
  constructor
  · intro full someBit
    obtain ⟨j,first⟩ := scOne_least b someBit
    obtain ⟨x,num,m,_⟩ := index_value p (j+1)
    exact p.origin _ (p.symmetric (full o x m ⟨j,num,first⟩))
  rintro no z x _ ⟨j,_,first⟩
  exact (no ⟨j,first.1⟩).elim

theorem allRead (r : ReturnsAt K e f o) (unique : Range.Unique K) (b : Nat → Bool)
    (hit : polarSet (Links K) e (firstPolars (Links K) e f b) z) :
    (¬ ∃ n, b n=true) ∨ ∃ n, b n=true := by
  obtain ⟨p,anc,_⟩ := geometry r
  have atColumn (yes : ∃ n, b n=true) :
      ∃ j x, b j=true ∧ Numeral (Links K) e f (j+1) x ∧ Mark (Links K) e x ∧ Links K x z := by
    obtain ⟨j,first⟩ := scOne_least b yes
    obtain ⟨x,num,m,_⟩ := index_value p (j+1)
    exact ⟨j,x,first.1,num,m,hit x m ⟨j,num,first⟩⟩
  rcases columnCases p anc z with miss|⟨y,ry,yz⟩
  · left
    intro yes
    obtain ⟨_,x,_,_,m,xz⟩ := atColumn yes
    exact miss x m.radial xz
  rcases generatedDecides r ry ((Range.unique_iff r).mp unique y) with m|no
  · obtain ⟨k,num⟩ := markedIndex p m
    by_cases seen : scFin_any k b = true
    · obtain ⟨n,_,success⟩ := (scFin_some k b).mp seen
      exact .inr ⟨n,success⟩
    left
    intro yes
    obtain ⟨j,x,success,nx,mx,xz⟩ := atColumn yes
    have eq := print_neighbour p ry mx.radial yz xz
    have le : j+1 ≤ k := Nat.le_of_not_gt fun lt =>
      ((index_order p anc num nx).mpr lt).2 eq
    exact seen ((scFin_some k b).mpr ⟨j,Nat.le_of_lt le,success⟩)
  left
  intro yes
  obtain ⟨_,x,_,_,mx,xz⟩ := atColumn yes
  exact no (print_neighbour p mx.radial ry xz yz ▸ mx)

theorem allMeetIff (r : ReturnsAt K e f o) (unique : Range.Unique K) (b : Nat → Bool) :
    (∃ z, polarSet (Links K) e (firstPolars (Links K) e f b) z) ↔
      (¬ ∃ n, b n=true) ∨ ∃ n, b n=true := by
  constructor
  · rintro ⟨_,hit⟩
    exact allRead r unique b hit
  rintro (no|yes)
  · exact ⟨o,(fullProper r b).mpr no o⟩
  obtain ⟨j,first⟩ := scOne_least b yes
  obtain ⟨x,num,m,_⟩ := index_value r.spine (j+1)
  exact throughMember r.spine (allPairs r b) m ⟨j,num,first⟩

theorem properCost (r : ReturnsAt K e f o) (unique : Range.Unique K) :
    (∀ b, (¬ ∀ z, polarSet (Links K) e (firstPolars (Links K) e f b) z) →
      ∃ z, polarSet (Links K) e (firstPolars (Links K) e f b) z) ↔
    ∀ b : Nat → Bool, (¬¬ ∃ n, b n=true) → ∃ n, b n=true := by
  constructor
  · intro all b live
    exact ((allMeetIff r unique b).mp (all b fun full => live ((fullProper r b).mp full))).resolve_left live
  intro mp b proper
  exact (allMeetIff r unique b).mpr (.inr (mp b fun no => proper ((fullProper r b).mpr no)))

theorem unrestrictedCost (r : ReturnsAt K e f o) (unique : Range.Unique K) :
    (∀ b, ∃ z, polarSet (Links K) e (firstPolars (Links K) e f b) z) ↔
    ∀ b : Nat → Bool, (¬ ∃ n, b n=true) ∨ ∃ n, b n=true :=
  ⟨fun all b => (allMeetIff r unique b).mp (all b),fun all b => (allMeetIff r unique b).mpr (all b)⟩

/-- Compare two possibly different carriers. The unrestricted polar
    principles on a unique chart have the strength of radial uniqueness
    on a chart satisfying the full script law. -/
theorem twoCharts (r : ReturnsAt K e f o) (unique : Range.Unique K)
    {Y : Type} {L : Y → Y → Y → Prop} {i j k : Y} (law : Repeat.Law L i j k) :
    ((∀ b, (¬ ∀ z, polarSet (Links K) e (firstPolars (Links K) e f b) z) →
      ∃ z, polarSet (Links K) e (firstPolars (Links K) e f b) z) ↔ Range.Unique L) ∧
    ((∀ b, ∃ z, polarSet (Links K) e (firstPolars (Links K) e f b) z) ↔
      Range.Early L (Range.Unique L)) := by
  refine ⟨(properCost r unique).trans (ScriptLimit.unique_markov law).symm,?_⟩
  have s := ((Repeat.criterion L).mp law).1
  exact (unrestrictedCost r unique).trans ((chartAll s).symm.trans (combinedStrength law).symm)

open FieldModel ClaudeModel
open Probes (Entries)

/-- On the constructed countable complex chart the fixed-state side
    and its early record are already available. -/
theorem complexIntersection :
    let J := Entries (compactPoint (F:=Euclid.Complex))
    sameFocus J pe pf po ∧ Range.Early J (Range.Unique J) ∧
      (scOne_complete ↔ meets (Links J) pe pf po) := by
  intro J
  have r := Euclid.thermal.1
  have u := Euclid.radial_unique.2.1
  exact ⟨uniqueAgreement r u,Euclid.radial_unique.2.2.2.2.1,intersectionExact r u⟩

theorem realIntersection :
    let J := Entries (compactPoint (F:=Euclid.Line))
    sameFocus J pe pf po ∧ (scOne_complete ↔ meets (Links J) pe pf po) := by
  intro J
  have r := (growing_pair Euclid.Line).1
  have u := real_unique.2.1
  exact ⟨uniqueAgreement r u,intersectionExact r u⟩

theorem realComplexIntersection :
    meets (Links (Entries (compactPoint (F:=Euclid.Line)))) pe pf po ↔
    meets (Links (Entries (compactPoint (F:=Euclid.Complex)))) pe pf po :=
  realIntersection.2.symm.trans complexIntersection.2.2

theorem complexSelector :
    Nonempty scOne_selector ↔
    meets (Links (Entries (compactPoint (F:=Euclid.Complex)))) pe pf po :=
  scOne_data.trans (scOne_exact.symm.trans complexIntersection.2.2)

/-- The concrete supplier of uniqueness is provably outside the full
    script-reproduction hypothesis. -/
theorem complexSeparation :
    let J := Entries (compactPoint (F:=Euclid.Complex))
    Range.Early J (Range.Unique J) ∧ ¬ Repeat.Law J pe pf po :=
  ⟨complexIntersection.2.1,growing_incomplete.2.2.2.2.2.2⟩

end Concise.Front.Scope
