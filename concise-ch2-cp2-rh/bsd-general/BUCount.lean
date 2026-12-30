import BUGrid

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B p t : X}

/-- Count all hits in the p by p grid and include the point at infinity. -/
def BUCount (Q : X → X → Prop) (e o A B p N : X) : Prop :=
  ∃ m a s, am_mul Q e o p p m ∧ CountRead Q e o (BUHit Q e o A B p) m a s ∧
    IntrinsicSum Q a e N

/-- A cell and its error need only be computed once. Every other
    witness has the same squared difference up to row agreement. -/
theorem bu_decide (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (ht : rc_count Q e o t) : BUHit Q e o A B p t ∨ ¬ BUHit Q e o A B p t := by
  rcases rc_cases ht with to'|⟨l,hl,le⟩
  · refine .inr ?_
    rintro ⟨_,_,_,_,⟨_,ae,div⟩,_⟩
    exact roc_live w (residue_count w hp.1 div) ae to'
  obtain ⟨y,x,div⟩ := residue_exists w hl hp.1 hp.2.1
  have cell : BQCell Q e o p t x y := ⟨l,le,div⟩
  obtain ⟨z,hz,err⟩ := bu_error w hA hB (.inl div.2.1) (.inl div.1)
  obtain ⟨r,zz,_⟩ := am_total w (am_star_axis w (whole_real w hz)) z
  rcases cd_decide w hp.1 (whole_square w hz zz) with pr|miss
  · exact .inl ⟨x,y,z,r,cell,err,zz,pr⟩
  refine .inr ?_
  rintro ⟨u,v,a,b,other,diff,aa,pb⟩
  obtain ⟨ux,vy⟩ := bq_cell_unique w hp.1 other cell am_refl
  have az := bu_error_unique w diff err ux vy
  exact miss (cd_move w pb am_refl (am_congr w aa zz az az))

/-- The projective tally exists and agrees for any two names of the prime. -/
theorem bu_count (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p) :
    ∃ N, BUCount Q e o A B p N ∧ rc_count Q e o N ∧
      ∀ q R, SameRow Q p q → BUCount Q e o A B q R → SameRow Q N R := by
  obtain ⟨m,hm,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨a,s,read⟩ := count_read_exists w (T:=BUHit Q e o A B p)
    (fun _ ht => bu_decide w hA hB hp ht) hm
  obtain ⟨N,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  refine ⟨N,⟨m,a,s,pp,read,ae⟩,rc_succ (count_read_counts w read).2.1 ae,?_⟩
  rintro q R pq ⟨l,b,u,qq,other,be⟩
  have ab := (count_read_unique w (T:=BUHit Q e o A B p) (U:=BUHit Q e o A B q)
    (fun _ _ _ _ ts => ⟨fun h => bu_hit_move w h pq ts,
      fun h => bu_hit_move w h (am_rev pq) (am_rev ts)⟩)
    read other (am_congr w pp qq pq pq)).1
  exact (an_group w).single ((ag_rows w ab am_refl am_refl).mp ae) be

#print axioms BUCount
#print axioms bu_decide
#print axioms bu_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
