import ReturnUnitGeometry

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

open HistoricalGram
variable {s : mg_side Q e f} {q r : X} {A B C U V W : X × X × X}

/-- Each diagonal slot is a norm. Its kernel consists of the origin. -/
theorem mg_cone_slot (p : Spine Q e f o) (h : hg_slot Q e f a a x) :
    SquareValue Q e f x ∧ (Origin Q x ↔ Origin Q a) := by
  obtain ⟨b,ab,m⟩ := h
  refine ⟨⟨a,b,ab,m⟩,?_,?_⟩
  · intro z
    rcases p.split ab.radial with za|na
    · exact za
    exact (p.product_nonzero na (ab.live p na) m z).elim
  intro za
  obtain rfl := p.pin za
  exact p.incidence.rays.single (p.times_zero_left ab.1) m ▸ p.origin

theorem mg_cone_sum (p : Spine Q e f o) (sx : SquareValue Q e f x)
    (sy : SquareValue Q e f y) (add : Plus Q e f x y z) :
    Origin Q z ↔ Origin Q x ∧ Origin Q y := by
  have h := (p.incidence.projective_plus p.moves _ _ _).mpr add
  constructor
  · intro nz
    constructor
    · exact (p.split h.1).resolve_right (fun nx => norm_sum_live p sx sy nx add nz)
    exact (p.split h.2.1).resolve_right (fun ny =>
      norm_sum_live p sy sx ny ((Seed.moves p.incidence p.moves).commute p.origin add) nz)
  rintro ⟨zx,zy⟩
  exact (norm_equal p add).mpr zy ▸ zx

/-- The tail of either form has a nonnegative norm and vanishes
    precisely when both tail coordinates vanish. -/
theorem mg_cone_tail (st : Start Q e f o) (b₁ : hg_slot Q e f a a x)
    (b₂ : hg_slot Q e f b b y) (add : Plus Q e f x y z) :
    SquareValue Q e f z ∧ (Origin Q z ↔ Origin Q a ∧ Origin Q b) := by
  have p := st.1.spine
  obtain ⟨sx,l⟩ := mg_cone_slot p b₁
  obtain ⟨sy,r⟩ := mg_cone_slot p b₂
  exact ⟨square_sum p st.from_contact sx sy add,
    (mg_cone_sum p sx sy add).trans (and_congr l r)⟩

theorem mg_cone_triple (p : Spine Q e f o) :
    (Origin Q A.1 ∧ Origin Q A.2.1 ∧ Origin Q A.2.2) ↔ A=(o,o,o) := by
  constructor
  · rintro ⟨a,b,c⟩
    exact Prod.ext (p.pin a) (Prod.ext (p.pin b) (p.pin c))
  rintro rfl
  exact ⟨p.origin,p.origin,p.origin⟩

/-- The compact form is anisotropic on the full homogeneous space,
    including the chart at infinity. -/
theorem mg_cone_compact (st : Start Q e f o) (side : s.val=e)
    (aa : mg_form Q e f s A A u) :
    SquareValue Q e f u ∧ (u=o ↔ A=(o,o,o)) := by
  have p := st.1.spine
  obtain ⟨x,y,z,w,first,l,r,tail,sign⟩ := aa
  obtain ⟨sx,zero⟩ := mg_cone_slot p first
  obtain ⟨sw,both⟩ := mg_cone_tail st l r tail
  have add := (mg_pos p side).mp sign
  have eq : u=o ↔ Origin Q u := ⟨fun h => h.symm ▸ p.origin,fun h => p.pin h⟩
  exact ⟨square_sum p st.from_contact sx sw add,eq.trans
    ((mg_cone_sum p sx sw add).trans ((and_congr zero both).trans (mg_cone_triple p)))⟩

/-- Read the signed diagonal as a difference on the recovered axis.
    Equality is the null cone and strict comparison is the positive side. -/
theorem mg_cone_negative (p : Spine Q e f o) (side : Plus Q e f e s.val o)
    (aa : mg_form Q e f s A A u) (first : hg_slot Q e f A.1 A.1 x)
    (l : hg_slot Q e f A.2.1 A.2.1 y) (r : hg_slot Q e f A.2.2 A.2.2 z)
    (tail : Plus Q e f y z w) :
    Plus Q e f w u x ∧ (u=o ↔ x=w) ∧
    (SquareValue Q e f u ∧ ¬ Origin Q u ↔ NormBelow Q e f w x ∧ w≠x) := by
  obtain ⟨_,_,_,_,a,b,c,d,h⟩ := aa
  obtain rfl := hg_slot_unique p a first
  obtain rfl := hg_slot_unique p b l
  obtain rfl := hg_slot_unique p c r
  have ops := Seed.moves p.incidence p.moves
  obtain rfl := ops.single p.origin d tail
  have sub := (mg_neg p side).mp h
  refine ⟨sub,?_,and_congr ?_ (norm_strict p sub).symm⟩
  · exact ⟨fun eq => ((norm_equal p sub).mpr (eq.symm ▸ p.origin)).symm,
      fun eq => p.pin ((norm_equal p sub).mp eq.symm)⟩
  refine ⟨fun su => ⟨u,su,sub⟩,?_⟩
  rintro ⟨v,sv,other⟩
  exact ops.cancel p.origin other sub ▸ sv

/-- Even a nontrivial null vector must have nonzero first coordinate.
    At infinity only the zero triple has a diagonal represented by a norm. -/
theorem mg_cone_infinity (st : Start Q e f o) (side : Plus Q e f e s.val o)
    (aa : mg_form Q e f s A A u) (sq : SquareValue Q e f u) (zero : Origin Q A.1) :
    A=(o,o,o) ∧ u=o := by
  have p := st.1.spine
  obtain ⟨_,_,_,_,first,l,r,add,h⟩ := aa
  have sub := (mg_neg p side).mp h
  obtain ⟨sw,rest⟩ := mg_cone_tail st l r add
  have zx := (mg_cone_slot p first).2.mpr zero
  obtain ⟨zw,zu⟩ := (mg_cone_sum p sw sq sub).mp zx
  exact ⟨(mg_cone_triple p).mp ⟨zero,rest.mp zw⟩,p.pin zu⟩

theorem mg_cone_leading (st : Start Q e f o) (side : Plus Q e f e s.val o)
    (aa : mg_form Q e f s A A u) (sq : SquareValue Q e f u) (nu : ¬ Origin Q u) :
    ¬ Origin Q A.1 :=
  fun zero => nu ((mg_cone_infinity st side aa sq zero).2.symm ▸ st.1.spine.origin)

/-- The null cone is inhabited even after deleting the zero vector.
    No readings with this first argument can divide by its diagonal. -/
theorem mg_cone_witness (p : Spine Q e f o) (side : Plus Q e f e s.val o) :
    hg_vector Q e (e,e,o) ∧ (e,e,o) ≠ (o,o,o) ∧ mg_form Q e f s (e,e,o) (e,e,o) o ∧
    ∀ B q t, ¬ mg_read Q e f o s (e,e,o) B q t := by
  have re : Radial Q e e := .inl rfl
  have ro : Radial Q e o := zero_axis p.origin
  have unit : hg_slot Q e f e e e := ⟨e,adjoint_unit p,p.unit_left re⟩
  have zero : hg_slot Q e f o o o := ⟨o,adjoint_zero p,p.times_zero_left ro⟩
  have add := (Seed.moves p.incidence p.moves).plus_zero re p.origin
  have null : mg_form Q e f s (e,e,o) (e,e,o) o :=
    ⟨e,e,o,e,unit,unit,zero,add,(mg_neg p side).mpr add⟩
  refine ⟨⟨re,re,ro⟩,?_,null,?_⟩
  · intro eq
    have eo : e=o := congrArg Prod.fst eq
    exact p.unit (eo.symm ▸ p.origin)
  rintro B q t ⟨_,_,_,_,_,_,_,bb,_,nb,_⟩
  exact nb (mg_unique p null bb ▸ p.origin)

/-- Changing a homogeneous representative multiplies its diagonal by
    a live square, preserving both positivity and nullity. -/
theorem mg_cone_rescale (st : Start Q e f o) (aa : mg_form Q e f s A A u)
    (bb : mg_form Q e f s B B v) (sc : hg_scale Q e f k A B) (nk : ¬ Origin Q k) :
    (SquareValue Q e f u ↔ SquareValue Q e f v) ∧ (Origin Q u ↔ Origin Q v) := by
  have p := st.1.spine
  have rk := (product_axes sc.1).1
  obtain ⟨l,adj⟩ := adjoint_exists p rk
  obtain ⟨m,mul⟩ := p.product rk adj.1
  have nm := p.product_nonzero nk (adj.live p nk) mul
  have ru := (mg_adj p aa aa).1
  obtain ⟨t,prod⟩ := p.product ru (product_axis mul)
  have eq := mg_unique p (mg_scaled_norm p (cx_ab st) aa sc adj mul prod) bb
  subst t
  refine ⟨cor_frac_test st ⟨k,l,adj,mul⟩ nm (cx_ab st prod),?_,?_⟩
  · intro zu
    obtain rfl := p.pin zu
    exact p.incidence.rays.single (p.times_zero_left (product_axis mul)) prod ▸ p.origin
  intro zv
  exact (p.split ru).resolve_right (fun nu => p.product_nonzero nu nm prod zv)

/-- Normalizing the leading coordinate determines both the new
    representative and the multiplier uniquely. -/
theorem mg_cone_normalize (p : Spine Q e f o)
    (ha : hg_vector Q e A) (na : ¬ Origin Q A.1) :
    ∃ k a b, ¬ Origin Q k ∧ hg_scale Q e f k A (e,a,b) ∧
      (∀ l C, hg_scale Q e f l A C → C.1=e → l=k ∧ C=(e,a,b)) ∧
      ∃ x, Grid Q e f a b x := by
  obtain ⟨k,rk,nk,_,inv,_⟩ := p.two_sided_inverse ha.1 na
  obtain ⟨a,ma⟩ := p.product rk ha.2.1
  obtain ⟨b,mb⟩ := p.product rk ha.2.2
  have sc : hg_scale Q e f k A (e,a,b) := ⟨inv,ma,mb⟩
  refine ⟨k,a,b,nk,sc,?_,p.incidence.make p.moves (product_axis ma) (product_axis mb)⟩
  intro l C h lead
  have lk := p.cancel_right na (show Times Q e f l A.1 e from lead ▸ h.1) inv
  subst l
  exact ⟨rfl,hg_scale_unique p h sc⟩

/-- Every positive hyperbolic representative has exactly one normalized
    representative. Conversely any live scaling to one preserves positivity. -/
theorem mg_cone_affine (st : Start Q e f o) (side : Plus Q e f e s.val o)
    (ha : hg_vector Q e A) (aa : mg_form Q e f s A A u) :
    (SquareValue Q e f u ∧ ¬ Origin Q u) ↔
      ∃ k a b x v, ¬ Origin Q k ∧ hg_scale Q e f k A (e,a,b) ∧ Grid Q e f a b x ∧
        mg_form Q e f s (e,a,b) (e,a,b) v ∧ SquareValue Q e f v ∧ ¬ Origin Q v ∧
        ∀ l C, hg_scale Q e f l A C → C.1=e → l=k ∧ C=(e,a,b) := by
  have p := st.1.spine
  constructor
  · rintro ⟨su,nu⟩
    obtain ⟨k,a,b,nk,sc,one,x,g⟩ := mg_cone_normalize p ha (mg_cone_leading st side aa su nu)
    have h := (hg_scaled_valid sc).2
    obtain ⟨v,_,bb⟩ := mg_value p s h h
    obtain ⟨squares,zeros⟩ := mg_cone_rescale st aa bb sc nk
    exact ⟨k,a,b,x,v,nk,sc,g,bb,squares.mp su,fun z => nu (zeros.mpr z),one⟩
  rintro ⟨_,_,_,_,_,nk,sc,_,bb,sv,nv,_⟩
  obtain ⟨squares,zeros⟩ := mg_cone_rescale st aa bb sc nk
  exact ⟨squares.mpr sv,fun z => nv (zeros.mp z)⟩

/-- On the compact side the exact domain of the two readings is all
    pairs of nonzero homogeneous vectors. -/
theorem mg_cone_domain (st : Start Q e f o) (side : s.val=e)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) :
    (A≠(o,o,o) ∧ B≠(o,o,o)) ↔ ∃ q t, mg_read Q e f o s A B q t := by
  have p := st.1.spine
  obtain ⟨u,_,aa⟩ := mg_value p s ha ha
  obtain ⟨v,_,bb⟩ := mg_value p s hb hb
  have ca := (mg_cone_compact st side aa).2
  have cb := (mg_cone_compact st side bb).2
  constructor
  · rintro ⟨na,nb⟩
    obtain ⟨q,t,read,_⟩ := (mg_domain p (cx_ab st) ha hb aa bb).mp
      ⟨fun z => na (ca.mp (p.pin z)),fun z => nb (cb.mp (p.pin z))⟩
    exact ⟨q,t,read⟩
  rintro ⟨q,t,_,_,_,_,_,_,_,a,b,nu,nv,_⟩
  exact ⟨fun h => nu (((mg_unique p a aa).trans (ca.mpr h)).symm ▸ p.origin),
    fun h => nv (((mg_unique p b bb).trans (cb.mpr h)).symm ▸ p.origin)⟩

/-- Non-nullity alone leaves additional indefinite directions. This
    vector at infinity admits the two readings but cannot be normalized
    to the affine chart and its diagonal is not a norm. -/
theorem mg_cone_exterior (st : Start Q e f o) (side : Plus Q e f e s.val o) :
    hg_vector Q e (o,e,o) ∧ mg_form Q e f s (o,e,o) (o,e,o) s.val ∧
    ¬ Origin Q s.val ∧ ¬ SquareValue Q e f s.val ∧
    (∀ k a b, ¬ hg_scale Q e f k (o,e,o) (e,a,b)) ∧
    ∃ q t, mg_read Q e f o s (o,e,o) (o,e,o) q t := by
  have p := st.1.spine
  have re : Radial Q e e := .inl rfl
  have ro : Radial Q e o := zero_axis p.origin
  have ha : hg_vector Q e (o,e,o) := ⟨ro,re,ro⟩
  have unit : hg_slot Q e f e e e := ⟨e,adjoint_unit p,p.unit_left re⟩
  have zero : hg_slot Q e f o o o := ⟨o,adjoint_zero p,p.times_zero_left ro⟩
  have aa : mg_form Q e f s (o,e,o) (o,e,o) s.val :=
    ⟨o,e,o,e,zero,unit,zero,(Seed.moves p.incidence p.moves).plus_zero re p.origin,
      (mg_neg p side).mpr side⟩
  have live := Temperature.live_right p s.property p.unit
  obtain ⟨q,t,read,_⟩ := (mg_domain p (cx_ab st) ha ha aa aa).mp ⟨live,live⟩
  exact ⟨ha,aa,live,fun sq => mg_cone_leading st side aa sq live p.origin,
    fun _ _ _ sc => Temperature.live_right p sc.1 p.unit p.origin,q,t,read⟩

#print axioms mg_cone_slot
#print axioms mg_cone_sum
#print axioms mg_cone_tail
#print axioms mg_cone_triple
#print axioms mg_cone_compact
#print axioms mg_cone_negative
#print axioms mg_cone_infinity
#print axioms mg_cone_leading
#print axioms mg_cone_witness
#print axioms mg_cone_rescale
#print axioms mg_cone_normalize
#print axioms mg_cone_affine
#print axioms mg_cone_domain
#print axioms mg_cone_exterior

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
