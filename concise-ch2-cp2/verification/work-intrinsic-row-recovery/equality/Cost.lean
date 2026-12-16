namespace Concise.EqualityTest
open LogicalStrength Tagged HelperLogic
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Screen Extraction
universe u v w
variable {X : Type} {K : X → X → X → Prop} {e f o : X}


/-- The common diagonal universe. Three groups of original schemes
    have become one, with all replacement conditions made explicit. -/
def remaining : Prop :=
  raw15.{0} ∧ raw15.{1} ∧ raw15.{u} ∧ fixed.{u} ∧ levels.{u} ∧
  erase.{1} ∧ erase.{u} ∧ erase.{u+1} ∧ blank ∧
  (tally.{0} ∧ addition.{0}) ∧ (tally.{u} ∧ addition.{u}) ∧
  (true=true) = (¬False) ∧ literals ∧ vacuous.{0} ∧ vacuous.{u} ∧
  zeroCopy.{0} ∧ zeroCopy.{u} ∧ certificate ∧ projective ∧
  liftStable

theorem cost :
    (historical.{u,u+1,u+1} ∧ extra) ∧ transport.{u} ↔ remaining.{u} := by
  apply Iff.trans joint
  constructor
  · rintro ⟨z,n,a,b,c,r,s,t,j,k,er,d,e,bk,x,y,tt,lt,w0,wu,h0,hu,ct,pr,st⟩
    have em := excluded (lift_of_constant b) st
    obtain ⟨fix,level⟩ := (combined b em).mp ⟨z,n,r,s,t,j,k⟩
    exact ⟨a,b,c,fix,level,er,d,e,bk,x,y,tt,lt,w0,wu,h0,hu,ct,pr,st⟩
  rintro ⟨a,b,c,fix,level,er,d,e,bk,x,y,tt,lt,w0,wu,h0,hu,ct,pr,st⟩
  have em := excluded (lift_of_constant b) st
  obtain ⟨z,n,r,s,t,j,k⟩ := (combined b em).mpr ⟨fix,level⟩
  exact ⟨z,n,a,b,c,r,s,t,j,k,er,d,e,bk,x,y,tt,lt,w0,wu,h0,hu,ct,pr,st⟩

/-- Recover the original helper at a further pair of universes.
    Only its two equation tests remain at that pair. -/
theorem further (h : remaining.{max v w}) :
    ((historical.{max v w,v+1,w+1} ∧ extra) ∧ transport.{max v w}) ↔ mapTests.{v+1,w+1} := by
  have all := joint.mp (cost.mpr h)
  obtain ⟨z,n,a,b,c,r,s,t,j,_,other⟩ := all
  have neg : negativeEquality.{max v w} := two_exact.mp n
  have em := historical_em (cost.mpr h).1.1
  have eq : raw23.{v+1,w+1} ↔ pointwise.{v+1,w+1} ∧ mapTests.{v+1,w+1} :=
    map_exact (fun {_} {_} _ _ e => neg e) em
  apply Iff.trans joint
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,q,_⟩
    exact (eq.mp q).2
  intro tests
  exact ⟨z,n,a,b,c,r,s,t,j,eq.mpr ⟨lowerTypes h.2.2.2.1,tests⟩,other⟩

theorem core_table (whole : WholeComparison K) :
    retained.{u,u+1,u+1} K ↔ remaining.{u} :=
  (reduction whole).symm.trans cost

theorem boundary :
    historical.{u,u+1,u+1} ∧ ((∀ P, positive P) ∧ (∀ P, negative P)) ↔
    propEquality ∧ fixed.{u} ∧ (∀ P : Prop, P ∨ ¬P) := by
  constructor
  · rintro ⟨h,tests⟩
    exact ⟨(exact_profile h).mpr tests,historical_fixed h,historical_em h⟩
  rintro ⟨pe,id,em⟩
  have h : historical.{u,u+1,u+1} :=
    (historical_relative pe).mpr ⟨fixed_exact.mp id,lowerTypes.{0,u} id,em⟩
  exact ⟨h,(exact_profile h).mp pe⟩

/-- A geometric observation of a complete endomorphism suffices.
    The proposition tested here may depend on the whole map. -/
theorem observation (s : OrbitSource K e f o) :
    fixed.{u} ↔ ∀ {A : Type u} (r : A → A), (∀ a, r a=a) →
      ∀ P : (A → A) → Prop, VerifiedBit K (P r) → VerifiedBit K (P (fun a => a)) := by
  apply Iff.trans unchanged_exact.symm
  exact ⟨fun h {_} r eq P v => (s.verified _).mpr (h r eq P ((s.verified _).mp v)),
    fun h {_} r eq P v => (s.verified _).mp (h r eq P ((s.verified _).mpr v))⟩


/-- Keep the independent polymorphic map signature unchanged when
    its two sort levels have no prescribed relation to u. -/
def independent : Prop :=
  raw15.{0} ∧ raw15.{1} ∧ raw15.{u} ∧ raw23.{v,w} ∧
  pointwise.{1,u+1} ∧ pointwise.{u+1,1} ∧
  mapTests.{0,1} ∧ mapTests.{1,1} ∧ mapTests.{1,u+1} ∧ mapTests.{u+1,1} ∧
  erase.{1} ∧ erase.{u} ∧ erase.{u+1} ∧ blank ∧
  (tally.{0} ∧ addition.{0}) ∧ (tally.{u} ∧ addition.{u}) ∧
  (true=true) = (¬False) ∧ literals ∧ vacuous.{0} ∧ vacuous.{u} ∧
  zeroCopy.{0} ∧ zeroCopy.{u} ∧ certificate ∧ projective ∧
  liftStable

theorem unrestricted_cost :
    (historical.{u,v,w} ∧ extra) ∧ transport.{u} ↔ independent.{u,v,w} := by
  apply Iff.trans joint
  have gaps (em : ∀ P : Prop, P ∨ ¬P) (n : negativeEquality.{0}) (t : negativeEquality.{u}) :
      (raw23.{0,1} ↔ pointwise.{0,1} ∧ mapTests.{0,1}) ∧
      (raw23.{1,1} ↔ pointwise.{1,1} ∧ mapTests.{1,1}) ∧
      (raw23.{1,u+1} ↔ pointwise.{1,u+1} ∧ mapTests.{1,u+1}) ∧
      (raw23.{u+1,1} ↔ pointwise.{u+1,1} ∧ mapTests.{u+1,1}) :=
    ⟨map_exact (fun {_} {_} _ _ e => n e) em,
     map_exact (fun {_} {_} _ _ e => n e) em,
     map_exact (fun {_} {_} _ _ e => t e) em,
     map_exact (fun {_} {_} _ _ e => t e) em⟩
  constructor
  · rintro ⟨z,n,a,b,c,r,s,t,j,k,er,d,e,bk,x,y,tt,lt,w0,wu,h0,hu,ct,pr,st⟩
    have em := excluded (lift_of_constant b) st
    obtain ⟨p,q,v1,v2⟩ := gaps em (two_exact.mp z) (two_exact.mp n)
    exact ⟨a,b,c,k,(v1.mp t).1,(v2.mp j).1,(p.mp r).2,(q.mp s).2,(v1.mp t).2,
      (v2.mp j).2,er,d,e,bk,x,y,tt,lt,w0,wu,h0,hu,ct,pr,st⟩
  rintro ⟨a,b,c,k,f,g,r,s,t,j,er,d,e,bk,x,y,tt,lt,w0,wu,h0,hu,ct,pr,st⟩
  have z : negativeEquality.{0} := singleton b s.2
  have n : negativeEquality.{u} := singleton b t.2
  obtain ⟨p,q,v1,v2⟩ := gaps (excluded (lift_of_constant b) st) z n
  have big : raw23.{1,u+1} := v1.mpr ⟨f,t⟩
  exact ⟨two_exact.mpr z,two_exact.mpr n,a,b,c,p.mpr ⟨lower_domain f,r⟩,
    q.mpr ⟨small_ext big,s⟩,big,v2.mpr ⟨g,j⟩,k,er,d,e,bk,x,y,tt,lt,w0,wu,h0,hu,ct,pr,st⟩

end Concise.EqualityTest
