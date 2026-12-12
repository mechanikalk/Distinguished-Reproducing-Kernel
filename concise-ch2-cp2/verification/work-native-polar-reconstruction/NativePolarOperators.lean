import NativePolarTranslations

/-! An ordered incidence frame fixes the quarter turn and the reflection
in the first axis. The underlying group needs neither mark. These are the
operators used by the scalar word construction. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Grid Opposite ChartMap)
open NativeJointOperatorScalarsCore (PointGroup QuarterTurn ScalarWord)
open NativeJointOperatorReflectionCore (Reflection)
open NativeRelationSelection (orthogonal)
open NativeCompletedScalarAlgebra (Scalar star_neg)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {e f : X}

def Mirror (Q : X → X → Prop) (e f x y : X) :=
  ∃ a b c, Grid Q e f a b x ∧ Opposite Q e f b c ∧ Grid Q e f a c y

def PolarOperators (Q : X → X → Prop) (e f : X) (G : PointGroup X) (J : QuarterTurn G)
    (K : Reflection G J) :=
  PolarGroup Q G ∧ (∀ x y, Turn Q e f x y ↔ y=J.act x) ∧ (∀ x y, Mirror Q e f x y ↔ y=K.act x)

theorem Relabel.mirror (r : Relabel Q R) (e f x y : X) :
    Mirror Q e f x y ↔ Mirror R (r.send e) (r.send f) (r.send x) (r.send y) := by
  constructor
  · rintro ⟨a,b,c,hx,hc,hy⟩
    exact ⟨_,_,_,(r.grid _ _ _ _ _).mp hx,(r.opposite _ _ _ _).mp hc,(r.grid _ _ _ _ _).mp hy⟩
  · rintro ⟨a,b,c,hx,hc,hy⟩
    obtain ⟨a,rfl⟩ := r.onto a
    obtain ⟨b,rfl⟩ := r.onto b
    obtain ⟨c,rfl⟩ := r.onto c
    exact ⟨_,_,_,(r.grid _ _ _ _ _).mpr hx,(r.opposite _ _ _ _).mpr hc,(r.grid _ _ _ _ _).mpr hy⟩

theorem mirror_xy (C : ChartMap Q) (a b : Scalar) (y : X) :
    Mirror Q C.E C.F (C.xy a b) y ↔ y=C.xy a (-b) := by
  constructor
  · rintro ⟨p,q,r,hx,hr,hy⟩
    obtain ⟨rfl,rfl⟩ := (C.grid_xy _ _ _ _).mp hx
    obtain rfl := (C.opposite _ _).mp hr
    exact (C.grid _ _ _).mp hy
  · intro he
    exact ⟨_,_,_,(C.grid _ _ _).mpr rfl,(C.opposite _ _).mpr rfl,(C.grid _ _ _).mpr he⟩

theorem mirror_relabel (C : ChartMap Q) :
    ∃ r : Relabel Q Q, ∀ x y, Mirror Q C.E C.F x y ↔ y=r.send x := by
  have existsMirror (x : X) : ∃ y, Mirror Q C.E C.F x y := by
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    exact ⟨_,(mirror_xy C a b _).mpr rfl⟩
  let k := fun x => Classical.choose (existsMirror x)
  have image (a b : Scalar) : k (C.xy a b)=C.xy a (-b) :=
    (mirror_xy C a b _).mp (Classical.choose_spec (existsMirror _))
  have sq (x : X) : k (k x)=x := by
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    rw [image,image,show -(-b)=b by grind only]
  let r : Relabel Q Q := {
    send := k
    inj := fun {x y} h => (sq x).symm.trans ((congrArg k h).trans (sq y))
    onto := fun x => ⟨k x,sq x⟩
    respects := by
      intro x y
      obtain ⟨a,b,rfl⟩ := C.exists_xy x
      obtain ⟨c,d,rfl⟩ := C.exists_xy y
      rw [image,image,C.incident,C.incident,star_neg]
      grind only }
  refine ⟨r,fun x y => ?_⟩
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  exact (mirror_xy C a b y).trans ⟨fun h => h.trans (image a b).symm,fun h => h.trans (image a b)⟩

theorem PolarGroup.neg_xy {G : PointGroup X} (g : PolarGroup Q G) (C : ChartMap Q)
    (a b : Scalar) : G.neg (C.xy a b)=C.xy (-a) (-b) := by
  have hz : C.xy 0 0=G.zero := (g.1 _).mp ((C.origin _).mpr rfl)
  apply G.add_right_cancel (a:=C.xy a b)
  rw [G.neg_add,← hz]
  apply (g.grid C _ _ _).mp
  rw [C.addPoint,C.xy_iff]
  constructor <;> grind only

theorem PolarGroup.operators {G : PointGroup X} (g : PolarGroup Q G)
    (l : Relabel (@orthogonal 2) Q) (h : Frame Q e f) :
    ∃ (J : QuarterTurn G) (K : Reflection G J), PolarOperators Q e f G J K := by
  obtain ⟨r,hr⟩ := rotation_of_frame l h
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
  obtain ⟨k,hk⟩ := mirror_relabel C
  have turn (a b : Scalar) : r.send (C.xy a b)=C.xy b (-a) :=
    (turn_xy C a b _).mp ((hr.1.2 _ _).mpr rfl)
  have mirror (a b : Scalar) : k.send (C.xy a b)=C.xy a (-b) :=
    (mirror_xy C a b _).mp ((hk _ _).mpr rfl)
  let J : QuarterTurn G := {
    act := r.send
    additive := (r.group_transport g g).2.1
    square := by
      intro x
      obtain ⟨a,b,rfl⟩ := C.exists_xy x
      rw [turn,turn,g.neg_xy] }
  let K : Reflection G J := {
    act := k.send
    additive := (k.group_transport g g).2.1
    involutive := by
      intro x
      obtain ⟨a,b,rfl⟩ := C.exists_xy x
      rw [mirror,mirror,show -(-b)=b by grind only]
    anti_commute := by
      intro x
      change k.send (r.send x)=G.neg (r.send (k.send x))
      obtain ⟨a,b,rfl⟩ := C.exists_xy x
      rw [turn,mirror,mirror,turn,g.neg_xy,show -(-b)=b by grind only] }
  exact ⟨J,K,g,hr.1.2,hk⟩

theorem polar_operators (l : Relabel (@orthogonal 2) Q) (h : Frame Q e f) :
    ∃ (G : PointGroup X) (J : QuarterTurn G) (K : Reflection G J), PolarOperators Q e f G J K := by
  obtain ⟨G,g,_⟩ := polar_group l
  exact ⟨G,g.operators l h⟩

variable {G : PointGroup X} {J : QuarterTurn G} {K : Reflection G J}
    {H : PointGroup Y} {U : QuarterTurn H} {V : Reflection H U}

theorem Relabel.operator_transport (r : Relabel Q R) (p : PolarOperators Q e f G J K)
    (q : PolarOperators R (r.send e) (r.send f) H U V) :
    (∀ x, r.send (J.act x)=U.act (r.send x)) ∧ ∀ x, r.send (K.act x)=V.act (r.send x) :=
  ⟨fun x => (q.2.1 _ _).mp ((r.turn _ _ _ _).mp ((p.2.1 x _).mpr rfl)),
    fun x => (q.2.2 _ _).mp ((r.mirror _ _ _ _).mp ((p.2.2 x _).mpr rfl))⟩

theorem Relabel.word_transport (r : Relabel Q R) (p : PolarOperators Q e f G J K)
    (q : PolarOperators R (r.send e) (r.send f) H U V) (w : ScalarWord) (x : X) :
    r.send (w.act G J x)=w.act H U (r.send x) := by
  obtain ⟨hz,ha,hn⟩ := r.group_transport p.1 q.1
  induction w generalizing x with
  | zero => exact hz
  | one => rfl
  | imag => exact (r.operator_transport p q).1 x
  | neg a ih => exact (hn _).trans (congrArg H.neg (ih x))
  | add a b ha' hb => exact (ha _ _).trans (NativeJointOperatorScalarsCore.congrArgTwo H.add (ha' x) (hb x))
  | mul a b ha' hb => exact (ha' _).trans (congrArg (a.act H U) (hb x))

theorem PolarOperators.unique {G' : PointGroup X} {J' : QuarterTurn G'} {K' : Reflection G' J'}
    (p : PolarOperators Q e f G J K) (q : PolarOperators Q e f G' J' K') :
    G=G' ∧ (∀ x, J.act x=J'.act x) ∧ ∀ x, K.act x=K'.act x :=
  ⟨p.1.unique q.1,(identityRelabel Q).operator_transport p q⟩

#print axioms Mirror
#print axioms PolarOperators
#print axioms Relabel.mirror
#print axioms polar_operators
#print axioms Relabel.operator_transport
#print axioms Relabel.word_transport
#print axioms PolarOperators.unique
end Concise.NativeIncidenceDiagram
