import NativeTranslationSection

/-! An occupied table with coincident marks. Its probes detect both points,
and its reversible sum cannot translate along the transverse pencil. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)

def collapsed (x y : Bool) := x=true ∧ y=true

def collapsedXor (x y : Bool) := Bool.rec (motive := fun _ => Bool) y (!y) x

def collapsedAdd (x y z : Bool) := collapsedXor x y = z

theorem collapsed_split (h : false=true) : False :=
  Eq.rec (motive := fun b _ => Bool.rec (motive := fun _ => Prop) True False b) True.intro h

theorem collapsed_origin : Origin collapsed false :=
  fun _ h => collapsed_split h.1

theorem collapsed_radial (k t : Bool) : Radial collapsed k t := by
  cases k
  · exact .inr fun ⟨_,h,_⟩ => collapsed_origin _ h
  cases t
  · exact .inr fun ⟨_,_,h⟩ => collapsed_origin _ h
  exact .inl rfl

theorem collapsed_same {k x y : Bool} (h : Same collapsed k x y) : x=y := by
  have t := h true (collapsed_radial k true)
  cases x
  · cases y
    · rfl
    exact (collapsed_origin true (t.mpr ⟨rfl,rfl⟩)).elim
  exact (t.mp ⟨rfl,rfl⟩).1.symm

theorem collapsed_motion : MotionCore collapsed true true false := by
  have id : Bridge collapsed collapsed Eq := by
    refine ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_⟩
    rintro _ _ _ _ rfl rfl
    exact Iff.rfl
  have image (x : Bool) : ImagePoint collapsed true false x := by
    cases x
    · exact .inl rfl
    exact image_self _ _ _
  exact ⟨collapsed_origin,fun _ h => ⟨h.2,h.1⟩,
    ⟨Eq,id,rfl,rfl,fun _ _ => rfl⟩,
    fun x => ⟨Eq,x,id,rfl,image x,fun _ h n => n (Eq.symm h)⟩,
    fun x => ⟨x,image x,ident,fun _ _ h => collapsed_same h⟩⟩

theorem collapsed_sum : Reversible collapsed collapsedAdd := by
  refine ⟨⟨fun _ _ => ⟨_,rfl⟩,?_,?_⟩,?_,?_⟩
  · intro o ho x
    cases o
    · cases x <;> exact ⟨rfl,rfl⟩
    exact (ho true ⟨rfl,rfl⟩).elim
  · intro k x u y v z w _ a b c d
    obtain rfl := collapsed_same a
    obtain rfl := collapsed_same b
    exact (Eq.trans (Eq.symm c) d) ▸ (ident : Same collapsed k z z)
  · intro x z
    exact ⟨collapsedXor x z,by cases x <;> cases z <;> rfl⟩
  · intro k x y z u v _ a b s
    have h := Eq.trans a ((collapsed_same s).trans (Eq.symm b))
    have eq : y=u := by
      cases x <;> cases y <;> cases u <;> first | rfl | exact (collapsed_split h).elim | exact (collapsed_split h.symm).elim
    exact eq ▸ (ident : Same collapsed k y y)

theorem collapsed_scale (a x : Bool) : ProjectiveScale collapsed true a x (a && x) := by
  let T := fun y z => (a && y) = z
  have d : Dilation collapsed T := by
    refine ⟨fun _ => ⟨_,rfl⟩,fun _ => collapsed_radial _ _,?_⟩
    intro k y z u v _ g l r
    obtain rfl := collapsed_same g
    exact (Eq.trans (Eq.symm l) r) ▸ (ident : Same collapsed k u u)
  exact ⟨collapsed_radial _ _,T,_,d,by cases a <;> rfl,rfl,fun _ => Iff.rfl⟩

theorem collapsed_recognize : Recognize collapsed true := by
  have id : Dilation collapsed Eq := by
    refine ⟨fun _ => ⟨_,rfl⟩,fun _ => collapsed_radial _ _,?_⟩
    rintro _ _ _ _ _ _ h rfl rfl
    exact h
  have hit (x : Bool) : ProbeHit collapsed Eq x true ↔ collapsed x true := by
    constructor
    · rintro ⟨_,rfl,v⟩
      exact v
    exact fun g => ⟨_,rfl,g⟩
  intro t a _ _ m
  have eq := (hit t).symm.trans ((m Eq id).trans (hit a))
  cases t
  · cases a
    · rfl
    exact (collapsed_origin true (eq.mpr ⟨rfl,rfl⟩)).elim
  exact (eq.mp ⟨rfl,rfl⟩).1.symm

theorem collapsed_relay (x : Bool) : Relay collapsed true x true true (!x) := by
  refine ⟨!x,!x,⟨true,x,fun _ _ => Iff.rfl,collapsed_scale true x,
    _,collapsed_sum.toProbeSum,?_⟩,?_,?_⟩
  · cases x <;> rfl
  · intro u v h
    refine ⟨(!x && u),⟨x,(x && u),fun D d => (h D d).symm,collapsed_scale x u,
      _,collapsed_sum.toProbeSum,?_⟩,collapsed_scale (!x) u⟩
    cases x <;> cases u <;> rfl
  · cases x
    · exact collapsed_scale true true
    exact collapsed_scale false false

theorem collapsed_column : UnitColumn collapsed true true := by
  intro x
  have h := collapsed_relay x
  have s := generated_stable collapsed true true
  have a : ProjectiveScale collapsed true (!x) true (!x) := by
    cases x
    · exact collapsed_scale true true
    exact collapsed_scale false true
  exact ⟨_,_,_,h,h,s.second (s.first s.seed a a) a (collapsed_scale (!x) (!x))⟩

theorem collapsed_example :
    MotionCore collapsed true true false ∧ (∃ T, Reversible collapsed T) ∧
    (∃ x y, collapsed x y) ∧ ¬ Gap collapsed true false ∧
    (¬ ∃ M, Slide collapsed true M ∧ M false true) ∧
    Recognize collapsed true ∧ UnitColumn collapsed true true := by
  refine ⟨collapsed_motion,⟨_,collapsed_sum⟩,⟨true,true,rfl,rfl⟩,?_,?_,
    collapsed_recognize,collapsed_column⟩
  · rintro ⟨_,n,v⟩
    exact n ((collapsed_same v) ▸ collapsed_origin)
  rintro ⟨_,m,w⟩
  exact collapsed_split (collapsed_same (m.along w))

#print axioms collapsed
#print axioms collapsedXor
#print axioms collapsedAdd
#print axioms collapsed_split
#print axioms collapsed_origin
#print axioms collapsed_radial
#print axioms collapsed_same
#print axioms collapsed_motion
#print axioms collapsed_sum
#print axioms collapsed_scale
#print axioms collapsed_recognize
#print axioms collapsed_relay
#print axioms collapsed_column
#print axioms collapsed_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
