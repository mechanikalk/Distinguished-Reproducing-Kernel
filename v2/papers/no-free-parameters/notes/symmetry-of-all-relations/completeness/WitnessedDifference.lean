import RepeatSelection

/-!
Preserving witnessed failures of symmetry under the common response.
All three labels move. The returning table may witness a failure at a
different triple. No decision procedure for symmetry is assumed.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace Concise.FieldModel.SymmetryReview

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open SymReturn Marks EdgeTest

variable {X : Type} {K L : X → X → X → Prop} {e f o : X} {D : X → X → Prop}

/-- A true triple is carried to a false one. -/
def Breaks (K : X → X → X → Prop) (D : X → X → Prop) :=
  ∃ x y z u v w, D x u ∧ D y v ∧ D z w ∧ K x y z ∧ ¬ K u v w

/-- Each witnessed failure remains detectable somewhere for the same relation. -/
def Witnessed (K L : X → X → X → Prop) :=
  ∀ D, Covers D → Breaks K D → Breaks L D

theorem Breaks.excludes (b : Breaks K D) : ¬ Corresponds D K K := by
  obtain ⟨_,_,_,_,_,_,a,c,d,k,n⟩ := b
  exact fun g => n ((g.2 a c d).mp k)

theorem witnessed_of_agree (a : Agree K L) : Witnessed K L := by
  rintro D _ ⟨x,y,z,u,v,w,dx,dy,dz,k,no⟩
  exact ⟨x,y,z,u,v,w,dx,dy,dz,(a _ _ _).mp k,fun t => no ((a _ _ _).mpr t)⟩

section
variable (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
include r h

/-- A relabeling fixing the origin and unit cannot break just the origin
    entry. A witnessed failure there forces every script to have a centre. -/
theorem recovery_of_break (rig : RigidMap D) (doo : D o o) (dee : D e e)
    (b : Breaks (Common.Shared K e) D) : Agree K (Common.Shared K e) := by
  obtain ⟨x,y,z,u,v,w,dx,dy,dz,old,no⟩ := b
  apply (Repeat.fixed_hits r h).mpr
  obtain ⟨k,hits⟩ := (Repeat.simultaneous r h x y z).mp old
  apply hits.resolve_left
  rintro ⟨rfl,rfl⟩
  have ze := ActionFrame.single r k (r.1.1 _)
  subst z
  rw [rig.1 dx doo,rig.1 dy doo,rig.1 dz dee] at no
  exact no old

/-- Exchange the unit's axial partner and a phase point. The swap fixes
    both marks and destroys a specific zero comparison. -/
theorem discriminating_swap :
    ∃ D : X → X → Prop, Covers D ∧ RigidMap D ∧ (∀ x y, D x y → D y x) ∧
      D o o ∧ D e e ∧ Breaks K D ∧
      (Breaks (Common.Shared K e) D ↔ Agree K (Common.Shared K e)) := by
  have p := r.spine
  have d := r.source.diagonal.tests
  have a := d.1.geometry.anchor
  obtain ⟨_,tr⟩ := Repeat.has_script h
  obtain ⟨i,j,star,ij,_⟩ := tr.1
  have ad := (conjugate_iff p a).mp ((projective_star_iff p).mp star)
  have ie : i≠e := by
    intro k
    subst i
    have je := adjoint_unique p ad (adjoint_unit p)
    exact Polar.clean p a e (je ▸ ij)
  have je : j≠e := by
    intro k
    subst j
    exact ie (adjoint_unique p (ad.reverse p) (adjoint_unit p))
  have io : i≠o := fun q => p.origin j (q ▸ ij)
  have ei : ¬ Links K e i := fun q =>
    je (Marks.unique d star.1 star.2.1 (.inl rfl) (.inl ij) (.inl (links_swap q)))
  obtain ⟨b,rb,tag⟩ := Marks.total d (x:=e) (.inl rfl)
  have eb := tag.resolve_right (fun z => p.unit z.1)
  have bo : b≠o := fun q => p.origin e (q ▸ links_swap eb)
  have be : b≠e := fun q => Polar.clean p a e (q ▸ eb)
  have bi : b≠i := fun q => ei (q ▸ eb)
  obtain ⟨D,c,m,inv,swap,fix⟩ := SymReturn.axis_swap p rb star.1 bi
  have doo := fix o (Ne.symm bo) (Ne.symm io)
  have dee := fix e (Ne.symm be) (Ne.symm ie)
  obtain ⟨z,_,k,_⟩ := ActionFrame.value r e b
  have tab := exact_graph r (Q:=Links K) (fun _ _ => Iff.rfl)
  have zo := p.pin ((compact_zero p a ((tab e b z).mp k)).mpr eb)
  have bad : Breaks K D :=
    ⟨e,b,o,e,i,o,dee,swap,doo,zo ▸ k,fun q => ei (.inl ⟨o,e,q,r.1.1⟩)⟩
  exact ⟨D,c,m,inv,doo,dee,bad,recovery_of_break r h m doo dee,
    fun eq => witnessed_of_agree eq D c bad⟩

/-- Covering relations suffice. In the forward direction just one
    involutive permutation fixing the two marks is tested. -/
theorem witnessed_iff :
    Witnessed K (Common.Shared K e) ↔ Agree K (Common.Shared K e) := by
  obtain ⟨D,c,_,_,_,_,bad,test⟩ := discriminating_swap r h
  exact ⟨fun v => test.mp (v D c bad),witnessed_of_agree⟩

theorem witnessed_involutions_iff :
    (∀ D : X → X → Prop, Covers D → RigidMap D → (∀ x y, D x y → D y x) →
      D o o → D e e → Breaks K D → Breaks (Common.Shared K e) D) ↔
      Agree K (Common.Shared K e) := by
  obtain ⟨D,c,m,inv,doo,dee,bad,test⟩ := discriminating_swap r h
  exact ⟨fun v => test.mp (v D c m inv doo dee bad),
    fun eq d cov _ _ _ _ => witnessed_of_agree eq d cov⟩

end

#print axioms Breaks.excludes
#print axioms witnessed_of_agree
#print axioms recovery_of_break
#print axioms discriminating_swap
#print axioms witnessed_iff
#print axioms witnessed_involutions_iff

end Concise.FieldModel.SymmetryReview
