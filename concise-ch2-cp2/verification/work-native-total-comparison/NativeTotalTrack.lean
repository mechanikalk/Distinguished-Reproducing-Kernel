import NativeTotalLines

/-! A column step uses one leg of a paired change preserving all comparison labels.
The trial supplies such a leg for every nonzero centred move. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin Grid)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o : X}

def JointColumn (K : X → X → X → Prop) (o x y u : X) :=
  ∃ w, (w=o ∨ Partner K y w) ∧ PointShift (Links K) o x w u

def JointStable (K : X → X → X → Prop) (o : X) (S : X → X → Prop) :=
  (∀ x y u, JointColumn K o x y u → S x y → S u y) ∧
  (∀ x y v, JointColumn K o y x v → S x y → S x v) ∧ ∀ x y, S x x → S y y

def JointPath (K : X → X → X → Prop) (o x y u v : X) :=
  ∀ S, JointStable K o S → S x y → S u v

def JointPanel (K : X → X → X → Prop) (e f o a b c d : X) :=
  let Q := Links K
  ∃ x y u v, Grid Q e f a o x ∧ Grid Q e f o b y ∧ Grid Q e f c o u ∧ Grid Q e f o d v ∧
    JointPath K o x y u v

def JointTrack (K : X → X → X → Prop) (e f o b h z t : X) :=
  ∀ P : X → X → Prop, P e e →
    (∀ x y u v, P x y → JointPanel K e f o x b u e → JointPanel K e f o y h v e → P u v) →
    P z t

theorem joint_column (p : Spine (Links K) e f o) (w : Trial K e f o) (x y u : X) :
    JointColumn K o x y u ↔ PencilColumn (Links K) o x y u := by
  constructor
  · rintro ⟨z,r,s⟩
    refine ⟨z,r.imp id ?_,s⟩
    rintro ⟨M,_,m,yz⟩
    exact ⟨M,m.parallel,m.fixes p.origin (fun h => p.pin h),yz⟩
  rintro ⟨z,r,s⟩
  refine ⟨z,r.elim Or.inl ?_,s⟩
  rintro ⟨_,m,mo,yz⟩
  rcases point_origin_split p y with oy|ny
  · obtain rfl := p.pin oy
    apply Or.inl
    apply p.pin
    intro t a
    have nt : ¬ Origin (Links K) t := fun h => h z (links_swap a)
    exact p.origin t (((m.compare nt yz mo).mp ident t (.inl rfl)).mp a)
  exact w.move p.unit ny (p.radial_image m mo yz ny)

theorem joint_stable (p : Spine (Links K) e f o) (w : Trial K e f o) (S : X → X → Prop) :
    JointStable K o S ↔ PencilStable (Links K) o S :=
  ⟨fun h => ⟨fun _ _ _ r => h.1 _ _ _ ((joint_column p w _ _ _).mpr r),
    fun _ _ _ r => h.2.1 _ _ _ ((joint_column p w _ _ _).mpr r),h.2.2⟩,
   fun h => ⟨fun _ _ _ r => h.1 _ _ _ ((joint_column p w _ _ _).mp r),
    fun _ _ _ r => h.2.1 _ _ _ ((joint_column p w _ _ _).mp r),h.2.2⟩⟩

theorem joint_path (p : Spine (Links K) e f o) (w : Trial K e f o) (x y u v : X) :
    JointPath K o x y u v ↔ PencilPath (Links K) o x y u v :=
  ⟨fun g S h => g S ((joint_stable p w S).mpr h),fun g S h => g S ((joint_stable p w S).mp h)⟩

theorem joint_panel (p : Spine (Links K) e f o) (w : Trial K e f o) (a b c d : X) :
    JointPanel K e f o a b c d ↔ PencilPanel (Links K) e f o a b c d :=
  exists_congr fun x => exists_congr fun y => exists_congr fun u => exists_congr fun v =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (joint_path p w x y u v))))

theorem joint_track (p : Spine (Links K) e f o) (w : Trial K e f o) (b h z t : X) :
    JointTrack K e f o b h z t ↔ PencilTrack (Links K) e f o b h z t :=
  ⟨fun k P s step => k P s fun x y u v l m n =>
    step x y u v l ((joint_panel p w _ _ _ _).mp m) ((joint_panel p w _ _ _ _).mp n),
   fun k P s step => k P s fun x y u v l m n =>
    step x y u v l ((joint_panel p w _ _ _ _).mpr m) ((joint_panel p w _ _ _ _).mpr n)⟩

#print axioms JointColumn
#print axioms JointStable
#print axioms JointPath
#print axioms JointPanel
#print axioms JointTrack
#print axioms joint_column
#print axioms joint_stable
#print axioms joint_path
#print axioms joint_panel
#print axioms joint_track
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
