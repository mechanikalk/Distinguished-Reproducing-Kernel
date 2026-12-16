namespace Concise.EqualityTest
open LogicalStrength Tagged HelperLogic
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Screen Extraction
universe u v w
variable {X : Type} {K : X → X → X → Prop} {e f o : X}


/-- Test self-comparisons only. -/
def sameMap : Prop :=
  ∀ {A : Sort v} {B : A → Sort w} (f : ∀ i, B i),
    (f=f) = (∀ i, f i=f i)

/-- If a comparison fails at one input, require a literal truth value
    for the pointwise product. No equality of functions occurs here. -/
def failed : Prop :=
  ∀ {A : Sort v} {B : A → Sort w} (f g : ∀ i, B i),
    (∃ i, f i ≠ g i) → canonical (∀ i, f i=g i)

def mapTests : Prop := sameMap.{v,w} ∧ failed.{v,w}

/-- The instance on a singleton recovers every negative equation,
    hence the original numeral rule as well. -/
theorem singleton (sm : raw15.{1}) (test : failed.{1,u+1}) : negativeEquality.{u} := by
  intro A x y ne
  have c := @test Unit (fun _ => A) (fun _ => x) (fun _ => y) ⟨(),ne⟩
  exact (@sm (x=y) Unit ⟨()⟩).symm.trans (no (fun h => ne (h ())) c)

/-- Normalization of the negative equation between distinct functions. -/
def negativeMap : Prop :=
  ∀ {A : Sort v} {B : A → Sort w} (f g : ∀ i, B i),
    f≠g → (f=g)=False

theorem map_exact (neg : negativeMap.{v,w}) (em : ∀ P : Prop, P ∨ ¬P) :
    raw23.{v,w} ↔ pointwise.{v,w} ∧ mapTests.{v,w} := by
  constructor
  · intro h
    refine ⟨logic23obstruction.mp (function_logical h),fun {_} {_} f => @h _ _ f f,?_⟩
    intro A B f g miss
    obtain ⟨i,m⟩ := miss
    have n : f≠g := fun e => m (congrArg (fun k => k i) e)
    exact .inl ((@h _ _ f g).symm.trans (neg f g n))
  rintro ⟨ext,diag,failure⟩ A B f g
  rcases em (∃ i, f i ≠ g i) with bad|good
  · have z : ¬(∀ i, f i=g i) := fun h => bad.elim (fun i n => n (h i))
    have ne : f≠g := fun e => z (fun i => congrArg (fun t => t i) e)
    exact (neg f g ne).trans (no z (failure f g bad)).symm
  have e : f=g := ext (fun i => (em (f i=g i)).resolve_right (fun n => good ⟨i,n⟩))
  subst g
  exact diag f

def levels : Prop :=
  mapTests.{0,1} ∧ mapTests.{1,1} ∧ mapTests.{1,u+1} ∧
    mapTests.{u+1,1} ∧ mapTests.{u+1,u+1}

/-- One diagonal universe gives all five instances, including the
    two mixed domain and codomain levels. -/
theorem combined (sm : raw15.{1}) (em : ∀ P : Prop, P ∨ ¬P) :
    raw01.{0} ∧ raw01.{u} ∧ raw23.{0,1} ∧ raw23.{1,1} ∧ raw23.{1,u+1} ∧
      raw23.{u+1,1} ∧ raw23.{u+1,u+1} ↔ fixed.{u} ∧ levels.{u} := by
  have rewriteAll (n : negativeEquality.{0}) (t : negativeEquality.{u}) :
      (raw23.{0,1} ↔ pointwise.{0,1} ∧ mapTests.{0,1}) ∧
      (raw23.{1,1} ↔ pointwise.{1,1} ∧ mapTests.{1,1}) ∧
      (raw23.{1,u+1} ↔ pointwise.{1,u+1} ∧ mapTests.{1,u+1}) ∧
      (raw23.{u+1,1} ↔ pointwise.{u+1,1} ∧ mapTests.{u+1,1}) ∧
      (raw23.{u+1,u+1} ↔ pointwise.{u+1,u+1} ∧ mapTests.{u+1,u+1}) :=
    ⟨map_exact (fun {_} {_} _ _ e => n e) em,
     map_exact (fun {_} {_} _ _ e => n e) em,
     map_exact (fun {_} {_} _ _ e => t e) em,
     map_exact (fun {_} {_} _ _ e => t e) em,
     map_exact (fun {_} {_} _ _ e => t e) em⟩
  constructor
  · rintro ⟨n,t,a,b,c,d,f⟩
    obtain ⟨p,q,r,s,z⟩ := rewriteAll (two_exact.mp n) (two_exact.mp t)
    exact ⟨fixed_exact.mpr (z.mp f).1,(p.mp a).2,(q.mp b).2,(r.mp c).2,(s.mp d).2,(z.mp f).2⟩
  rintro ⟨h,a,b,c,d,f⟩
  have n : negativeEquality.{0} := singleton sm b.2
  have t : negativeEquality.{u} := singleton sm c.2
  obtain ⟨p,q,r,s,z⟩ := rewriteAll n t
  obtain ⟨u1,u2,u3,u4,u5⟩ := mixed h
  exact ⟨two_exact.mpr n,two_exact.mpr t,p.mpr ⟨u1,a⟩,q.mpr ⟨u2,b⟩,
    r.mpr ⟨u3,c⟩,s.mpr ⟨u4,d⟩,z.mpr ⟨u5,f⟩⟩

end Concise.EqualityTest
