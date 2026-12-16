import TurnAdjoint

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}



/-- A comparison reversal fixes a row on the orbit of the second
    mark exactly when its multiplier admits a unit solution b* c = b. -/
theorem mirror_row (r : ReturnsAt K e f o) (g : Corresponds D K K)
    (sub : ∀ x y, D x y → Acts (Links K) e f c true x y) :
    (∃ M x y, Corresponds M K K ∧ Transport K M ∧ M f x ∧ D x y ∧ SameRow (Links K) x y) ↔
      ∃ b u, Adjoint (Links K) e f b u ∧ Times (Links K) e f b u e ∧ Times (Links K) e f u c b := by
  have p := r.spine
  constructor
  · rintro ⟨M,x,y,m,_,mx,dy,same⟩
    obtain ⟨b,⟨_,adj,mul⟩,gx⟩ := rotation_image r m mx
    obtain ⟨u,v,bu,uc,gy⟩ := acts_product p gx (sub _ _ dy)
    change Adjoint (Links K) e f b u at bu
    obtain rfl := adjoint_unique p adj bu
    obtain rfl := (p.incidence.coords p.moves gx gy same).2
    exact ⟨_,_,adj,mul,uc⟩
  rintro ⟨b,u,bu,mul,uc⟩
  have unit : UnitFactor (Links K) e f b := ⟨_,bu,mul⟩
  obtain ⟨m,t⟩ := rotation r unit
  obtain ⟨x,mx⟩ := m.1.1 f
  have gx := (rotation_mark p unit).mp mx
  obtain ⟨y,dy⟩ := g.1.1 x
  obtain ⟨w,v,bw,wc,gy⟩ := acts_product p gx (sub _ _ dy)
  change Adjoint (Links K) e f b w at bw
  obtain rfl := adjoint_unique p bu bw
  obtain rfl := p.incidence.rays.single uc wc
  exact ⟨_,x,y,m,t,mx,dy,p.labels gx gy⟩

theorem mirrors_iff (r : ReturnsAt K e f o) :
    (∀ D, Corresponds D K K → Crosses K D →
      ∃ M x y, Corresponds M K K ∧ Transport K M ∧ M f x ∧ D x y ∧ SameRow (Links K) x y) ↔
    (∀ c, UnitFactor (Links K) e f c →
      ∃ b u, Adjoint (Links K) e f b u ∧ Times (Links K) e f b u e ∧ Times (Links K) e f u c b) := by
  constructor
  · intro fixed c unit
    obtain ⟨g,t⟩ := action r unit true
    exact (mirror_row r g (fun _ _ a => a)).mp (fixed _ g t)
  intro halves D g t
  obtain ⟨c,unit,sub⟩ := action_factor r (bit:=true) g t
  exact (mirror_row r g sub).mpr (halves c unit)

/-- On the unit circle the fixed point equation is exactly squaring. -/
theorem half_iff (p : Spine Q e f o) (ab : Abelian Q e f) (unit : Times Q e f b u e) :
    Times Q e f u c b ↔ Times Q e f b b c := by
  constructor
  · intro h
    exact p.inverse_undo unit h
  exact fun sq => p.inverse_undo (ab unit) sq




/-- The quotient of two conjugates has unit norm. -/
theorem unit_quotient (p : Spine Q e f o) (ab : Abelian Q e f)
    (xy : Adjoint Q e f x y) (nx : ¬ Origin Q x) (cy : Times Q e f c y x) :
    UnitFactor Q e f c := by
  obtain ⟨v,cv⟩ := adjoint_exists p (product_axes cy).1
  obtain ⟨_,vx⟩ := p.product cv.1 xy.radial
  obtain rfl := adjoint_unique p (cv.product p (xy.reverse p) cy (ab vx)) xy
  obtain ⟨_,mul⟩ := p.product cv.radial cv.1
  exact ⟨_,cv,p.cancel_right nx (p.associate mul vx cy) (p.unit_left xy.radial) ▸ mul⟩

/-- A fixed transverse row for each reversal produces a fixed scalar
    square root of each norm. No choice of a half phase is made globally. -/
theorem norms_of_halves (p : Spine Q e f o) (ab : Abelian Q e f)
    (half : ∀ c, UnitFactor Q e f c →
      ∃ b u, Adjoint Q e f b u ∧ Times Q e f b u e ∧ Times Q e f u c b) :
    FixedRoots Q e f := by
  rintro w ⟨x,y,xy,mul⟩
  rcases p.split xy.radial with zero|nx
  · obtain rfl := p.pin zero
    obtain rfl := adjoint_unique p xy (adjoint_zero p)
    exact ⟨_,xy,mul⟩
  obtain ⟨c,_,cy,_⟩ := p.divide_right xy.1 (xy.live p nx) xy.radial
  obtain ⟨b,u,bu,unit,uc⟩ := half c (unit_quotient p ab xy nx cy)
  obtain ⟨t,ux⟩ := p.product bu.1 xy.radial
  have by' := p.associate uc cy ux
  have fixed := (bu.reverse p).product p xy ux (ab by')
  exact ⟨t,fixed,product_rectangle p ab ux by' (ab unit) mul (p.unit_left (product_axis mul))⟩




theorem antipode_data (p : Spine Q e f o) (neg : Plus Q e f e c o) :
    Adjoint Q e f c c ∧ Times Q e f c c e := by
  have op := Seed.moves p.incidence p.moves
  have rc := ((op.vertical p.origin).mpr neg).axes.2.1
  obtain ⟨d,cd⟩ := adjoint_exists p rc
  obtain ⟨_,sum⟩ := op.sum_exists p.origin (.inl rfl) cd.1
  obtain rfl := adjoint_unique p ((adjoint_unit p).add p cd neg sum) (adjoint_zero p)
  obtain rfl := op.cancel p.origin neg sum
  obtain ⟨_,cc⟩ := p.product rc rc
  have add := p.left_dist neg (p.unit_right rc) cc (p.times_zero_right rc)
  exact ⟨cd,op.cancel p.origin add (op.commute p.origin neg) ▸ cc⟩

theorem antipode_unit (p : Spine Q e f o) (neg : Plus Q e f e c o) :
    UnitFactor Q e f c := ⟨c,antipode_data p neg⟩

theorem phase_of_halves (p : Spine Q e f o)
    (half : ∀ c, UnitFactor Q e f c →
      ∃ b u, Adjoint Q e f b u ∧ Times Q e f b u e ∧ Times Q e f u c b) :
    ∃ i, AxialPhase Q e f o i := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨c,neg⟩ := op.solve p.origin (.inl rfl) (zero_axis p.origin)
  obtain ⟨b,u,bu,unit,uc⟩ := half c (antipode_unit p neg)
  exact ⟨b,u,bu,unit,op.commute p.origin
    (p.left_dist neg (p.unit_right bu.1) uc (p.times_zero_right bu.1))⟩

/-- Normalize a nonzero chord by the fixed root of its squared length. -/
theorem normalize_chord (p : Spine Q e f o) (ab : Abelian Q e f)
    (roots : FixedRoots Q e f) (xy : Adjoint Q e f x y)
    (nx : ¬ Origin Q x) (rc : Radial Q e c) (yc : Times Q e f y c x) :
    ∃ b u, Adjoint Q e f b u ∧ Times Q e f b u e ∧ Times Q e f u c b := by
  obtain ⟨n,prod⟩ := p.product xy.radial xy.1
  obtain ⟨t,ft,tt⟩ := roots n ⟨_,_,xy,prod⟩
  have nn := p.product_nonzero nx (xy.live p nx) prod
  have nt : ¬ Origin Q t := by
    intro zero
    obtain rfl := p.pin zero
    exact nn ((p.incidence.rays.single tt (p.times_zero_left ft.1)).symm ▸ p.origin)
  obtain ⟨b,rb,bt,_⟩ := p.divide_right ft.1 nt xy.radial
  obtain ⟨u,bu⟩ := adjoint_exists p rb
  obtain ⟨_,ut⟩ := p.product bu.1 ft.1
  obtain rfl := adjoint_unique p (bu.product p ft bt (ab ut)) xy
  obtain ⟨_,mul⟩ := p.product rb bu.1
  have unit := p.cancel_right nn (product_rectangle p ab mul tt bt ut prod)
    (p.unit_left (product_axis prod))
  obtain ⟨_,uc⟩ := p.product bu.1 rc
  have eq := p.cancel_right nt (p.associate (ab uc) ut (ab yc)) bt
  exact ⟨b,u,bu,unit ▸ mul,eq ▸ uc⟩


theorem halves_of_chord (p : Spine Q e f o) (ab : Abelian Q e f)
    (roots : FixedRoots Q e f) (phase : ∃ i, AxialPhase Q e f o i)
    (c : X) (unit : UnitFactor Q e f c) :
    ∃ b u, Adjoint Q e f b u ∧ Times Q e f b u e ∧ Times Q e f u c b := by
  obtain ⟨d,cd,prod⟩ := unit
  have op := Seed.moves p.incidence p.moves
  obtain ⟨x,add⟩ := op.sum_exists p.origin (.inl rfl) cd.radial
  rcases p.split add.1 with zero|nx
  · obtain rfl := p.pin zero
    obtain ⟨i,j,ij,mul,neg⟩ := phase
    obtain ⟨_,jc⟩ := p.product ij.1 cd.radial
    have z := p.left_dist add (p.unit_right ij.1) jc (p.times_zero_right ij.1)
    exact ⟨i,j,ij,mul,op.cancel p.origin z (op.commute p.origin neg) ▸ jc⟩
  obtain ⟨y,sum⟩ := op.sum_exists p.origin (.inl rfl) cd.1
  have xy := (adjoint_unit p).add p cd add sum
  obtain ⟨_,yc⟩ := p.product xy.1 cd.radial
  have h := p.right_dist sum (p.unit_left cd.radial) (ab prod) yc
  have eq := p.incidence.single p.moves h (op.commute p.origin add)
  exact normalize_chord p ab roots xy nx cd.radial (eq ▸ yc)




/-- To repeat a motion in two identical stages one needs only a
    symmetric relation covering its actual transitions. Endpoint
    representatives need not be unique. -/
theorem steps_iff (r : ReturnsAt K e f o) :
    (∀ D, Corresponds D K K → Transport K D →
        ∃ M, Corresponds M K K ∧ Transport K M ∧ ∀ x y, D x y → ∃ z, M x z ∧ M z y) ↔
      (∀ c, UnitFactor (Links K) e f c →
        ∃ b, UnitFactor (Links K) e f b ∧ Times (Links K) e f b b c) := by
  have p := r.spine
  constructor
  · intro steps c unit
    obtain ⟨g,v⟩ := rotation r unit
    obtain ⟨M,h,w,j⟩ := steps _ g v
    obtain ⟨b,hb,sub⟩ := action_factor r (bit:=false) h w
    obtain ⟨y,fy⟩ := g.1.1 f
    obtain ⟨z,fz,zy⟩ := j f y fy
    have gy := (rotation_mark p unit).mp fy
    have gz := (action_mark p hb false).mp (sub _ _ fz)
    obtain ⟨u,t,eq,ub,gt⟩ := acts_product p gz (sub _ _ zy)
    change b=u at eq
    obtain rfl := eq
    obtain rfl := (p.incidence.coords p.moves gy gt (fun _ => Iff.rfl)).2
    exact ⟨_,hb,ub⟩
  intro halves D g t
  obtain ⟨c,unit,sub⟩ := action_factor r (bit:=false) g t
  obtain ⟨b,hb,bb⟩ := halves c unit
  obtain ⟨u,v,eq,ub,_,chain⟩ := compose_actions r hb hb false false
  change b=u at eq
  obtain rfl := eq
  obtain rfl := p.incidence.rays.single bb ub
  obtain ⟨m,tot⟩ := action r hb false
  exact ⟨_,m,tot,fun x y xy => (chain x y).mpr (sub x y xy)⟩

#print axioms mirror_row
#print axioms mirrors_iff
#print axioms half_iff
#print axioms unit_quotient
#print axioms norms_of_halves
#print axioms antipode_data
#print axioms antipode_unit
#print axioms phase_of_halves
#print axioms normalize_chord
#print axioms halves_of_chord
#print axioms steps_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
