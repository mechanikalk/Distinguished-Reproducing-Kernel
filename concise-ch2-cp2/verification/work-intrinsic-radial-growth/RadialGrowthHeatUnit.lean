import RadialGrowthHeatScale


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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



/-- Cool only the reference. For each individual point, being
    generated is equivalent to a single crossing of its threshold. -/
theorem rg_cool_one (law : ReturnsAt K e f o) (row : K x x m) :
    Range.Generated K x ↔ ∃ (n : Nat) (w z : X), Weight K e f e n w ∧
      Times (Links K) e f m w z ∧ NormBelow (Links K) e f z e := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  obtain ⟨t,u,d,two,four,eight,oe,atE,val⟩ := Temperature.first law
  apply Iff.trans (Range.reach_iff law row)
  constructor
  · rintro ⟨b,mb,le⟩
    obtain ⟨n,get⟩ := Temperature.cold law mb
    obtain ⟨w,wt,sw,_⟩ := weight law e n
    obtain ⟨v,bw,lt⟩ := get n Nat.le.refl o e w oe wt
    obtain ⟨z,mw⟩ := p.product (norm_square_fixed p (Temperature.diagonal law row).1).1
      (norm_square_fixed p sw).1
    exact ⟨n,w,z,wt,mw,norm_trans p anc
      (norm_mul p (unit_central ab) sw (ab mw) (ab bw) le) ((norm_test p anc _ _).mp lt.1)⟩
  rintro ⟨n,w,z,wt,mw,le⟩
  obtain ⟨b,pw,inv⟩ := (val n w).mp wt
  obtain ⟨sw,nw⟩ := Temperature.positive law wt
  have mt := mark_add p (depth_unit p) (depth_unit p) two
  have mu := mark_add p mt mt four
  exact ⟨b,marked_power p (mark_add p mu mu eight) pw,
    (norm_mul_iff p (unit_central ab) sw nw (ab mw) (ab inv)).mp le⟩

/-- A reading of the test on unseparated names. All its operations
    and even the exponent index are interpreted on the table. -/
def rg_cools (K : X → X → X → Prop) (e x : X) :=
  let Q := Links K
  ∃ m d j v w z, K x x m ∧ K e e d ∧ Projective.exponent Q e d j v ∧
    Projective.inverse Q e v w ∧ Projective.times Q e m w z ∧ NormTest Q e z e

theorem rg_indices (p : Spine Q e f o) :
    (∃ j, Projective.exponent Q e d j v) ↔ ∃ n, Power Q e f d n v := by
  have mul := p.incidence.projective_times p.moves
  constructor
  · rintro ⟨j,rd,pow⟩
    refine pow (fun _ b => ∃ n, Power Q e f d n b) (fun _ _ => ⟨0,rd,rfl⟩) ?_
    rintro _ _ a b ⟨n,h⟩ _ k
    exact ⟨n+1,a,h,(mul a d b).mp k⟩
  rintro ⟨n,h⟩
  induction n generalizing v with
  | zero =>
    obtain ⟨rd,rfl⟩ := h
    exact ⟨o,rd,fun _ base _ => base _ p.origin⟩
  | succ _ ih =>
    obtain ⟨a,prev,step⟩ := h
    obtain ⟨j,rd,pow⟩ := ih prev
    have mj : Projective.Mark Q e j := pow (fun i _ => Projective.Mark Q e i)
      (fun _ z => Projective.Mark.zero z) (fun _ _ _ _ m s _ => m.step s)
    obtain ⟨i,inc⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
      (b:=e) mj.radial (.inl rfl)
    exact ⟨i,rd,fun P base next => next j i a v (pow P base next)
      ((p.incidence.projective_plus p.moves _ _ _).mpr inc) ((mul _ _ _).mpr step)⟩

theorem rg_cools_chart (law : ReturnsAt K e f o) (x : X) :
    rg_cools K e x ↔ Range.Generated K x := by
  obtain ⟨p,anc,_⟩ := Release.geometry law
  have mul := p.incidence.projective_times p.moves
  constructor
  · rintro ⟨m,d,j,v,w,z,row,atE,pow,inv,mw,le⟩
    obtain ⟨n,pw⟩ := (rg_indices p).mp ⟨j,pow⟩
    exact (rg_cool_one law row).mpr ⟨n,w,z,⟨d,v,atE,pw,(mul _ _ _).mp inv⟩,
      (mul _ _ _).mp mw,(norm_test p anc _ _).mp le⟩
  intro generated
  obtain ⟨m,_,row,_⟩ := Release.rises law x
  obtain ⟨n,w,z,⟨d,v,atE,pw,inv⟩,mw,le⟩ := (rg_cool_one law row).mp generated
  obtain ⟨j,pow⟩ := (rg_indices p).mpr ⟨n,pw⟩
  exact ⟨m,d,j,v,w,z,row,atE,pow,(mul _ _ _).mpr inv,(mul _ _ _).mpr mw,
    (norm_test p anc _ _).mpr le⟩

theorem rg_cools_map {Y : Type} {G : X → Y → Prop} {L : Y → Y → Y → Prop} {E U : Y}
    (p : DistinctAxis (Links K) e) (s : DistinctAxis (Links L) E)
    (d : Bridge (Links K) (Links L) G) (k : ir_carry G K L)
    (de : G e E) (dx : G x U) :
    rg_cools K e x ↔ rg_cools L E U := by
  refine ir_carry_exists d fun dm => ir_carry_exists d fun dd =>
    ir_carry_exists d fun dj => ir_carry_exists d fun dv =>
    ir_carry_exists d fun dw => ir_carry_exists d fun dz => ?_
  exact and_congr (k dx dx dm) (and_congr (k de de dd)
    (and_congr (ir_carry_exponent p s d de dd dj dv)
    (and_congr (ir_carry_inverse p s d de dv dw)
    (and_congr (ir_carry_times p s d de dm dw dz)
    (ir_carry_exists d fun dr => ir_carry_exists d fun dt =>
      and_congr (ir_carry_pairing p s d de dr dr dt)
        (ir_carry_plus p s d de dz dt de))))))

theorem rg_cooling (h : ir_table K) :
    ∃ e, (∃ o, ConstantRow K o e) ∧
      (∀ x, rg_cools K e x ↔ Range.Generated K x) ∧
      (Range.Unique K ↔ ∀ x, rg_cools K e x) := by
  have uniq := ir_generated h
  obtain ⟨e,o,g,c,eq⟩ := h
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,_,st,_⟩ := ir_iff.mp ⟨g,c⟩
  have r := (sx_dual st).1
  have s : DistinctAxis R E := fun _ v => sep _ _ v
  have k : ir_carry G K (Dual R E true) := fun dx dy dz =>
    (eq _ _ _).trans (ir_carry_dual p s d de true dx dy dz)
  have b : Bridge (Links K) (Links (Dual R E true)) G :=
    ⟨d.left,d.right,ir_links_map d k⟩
  have s' : DistinctAxis (Links (Dual R E true)) E := by
    intro x y _ l
    have edges := (sx_dual st).2.1
    exact sep _ _ fun z => (edges y z).trans ((l z).trans (edges x z).symm)
  have iff (x : X) : rg_cools K e x ↔ Range.Generated K x := by
    obtain ⟨u,dx⟩ := d.left x
    exact (rg_cools_map p s' b k de dx).trans
      ((rg_cools_chart r u).trans (ir_generated_map d k dx).symm)
  exact ⟨e,⟨o,fun z => (eq o z e).mpr ((ir_mark g c).2.1 z)⟩,iff,
    uniq.trans ⟨fun v x => (iff x).mpr (v x),fun v x => (iff x).mp (v x)⟩⟩

/-- Simultaneous thermal criterion on the chart of the original names.
    The temperature index may be chosen once for the whole table. -/
theorem rg_thermal (h : ir_table K) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      let A := Dual R E true
      Bridge (Links K) R G ∧ (∀ a b, SameRow R a b → a=b) ∧
      Start R E F O ∧ cl_datum A ∧ ir_carry G K A ∧
      (∀ a b : Nat, 1 ≤ b → (rg_decays A E F a b ↔ Range.Unique K ∧ b<a)) ∧
      (rg_decays A E F 2 1 ↔ Range.Unique K) := by
  obtain ⟨Y,R,G,E,F,O,d,sep,st,rep,k⟩ := ir_present h
  have test (a b : Nat) (hb : 1 ≤ b) : rg_decays (Dual R E true) E F a b ↔ Range.Unique K ∧ b<a :=
    (rg_sharp (sx_dual st).1 hb).trans (and_congr (ir_unique_map d k).symm Iff.rfl)
  exact ⟨Y,R,G,E,F,O,d,sep,st,sx_solution st rep,k,test,
    (test 2 1 Nat.le.refl).trans ⟨And.left,fun u => ⟨u,Nat.le.refl⟩⟩⟩


#print axioms rg_cool_one
#print axioms rg_cools
#print axioms rg_indices
#print axioms rg_cools_chart
#print axioms rg_cools_map
#print axioms rg_cooling
#print axioms rg_thermal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
