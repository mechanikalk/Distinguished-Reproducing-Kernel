import ProbeBase

/- On the first axis, the reading from the origin determines the norm.
   Translating by the fixed unit then recovers the trace. A relabelling
   moving even one point must take the adjoint branch everywhere. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram (Relabel)

namespace Probes
variable {X : Type} {K A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y z u v a b : X} {r : Relabel Q Q}

/-- Only the reading from the origin is compared, and only along one axis. -/
def OneReading (Q : X → X → Prop) (e f o : X) (A : X → X → X → Prop) :=
  ∃ r : Relabel Q Q, r.send e=e ∧ r.send f=f ∧ (∃ z, r.send z ≠ z) ∧
    ∀ x, Radial Q e x → ∃ a, A o x a ∧ A o (r.send x) a

theorem mirror_sum (re : r.send e=e) (rf : r.send f=f) (s : Plus Q e f x y z) :
    Plus Q e f (r.send x) (r.send y) (r.send z) := by
  have moved := (r.plus e f x y z).mp s
  rw [re,rf] at moved
  exact moved

theorem mirror_expand (p : Spine Q e f o) (adj : Adjoint Q e f x u)
    (xu : Times Q e f x u a) (s : Plus Q e f e x z) :
    ∃ b t w, Plus Q e f x u b ∧ Plus Q e f e b t ∧ Plus Q e f t a w ∧
      Projective.pairing Q e z z w := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,v'⟩ := ops.sum_exists p.origin (.inl rfl) adj.1
  obtain ⟨_,tr⟩ := ops.sum_exists p.origin adj.radial adj.1
  obtain ⟨_,et⟩ := ops.sum_exists p.origin (.inl rfl) tr.1
  obtain ⟨_,prod⟩ := p.product s.1 v'.1
  exact ⟨_,_,_,tr,et,gap_expand p s v' prod tr et xu,
    line_pair p s.1 ((adjoint_unit p).add p adj s v') prod⟩

theorem mirror_branch (h : FactorGeometry Q e f o) (c : Abelian Q e f)
    (g : RowGraph Q e f o A) (re : r.send e=e) (rf : r.send f=f)
    (read : ∀ x, Radial Q e x → ∃ a, A o x a ∧ A o (r.send x) a) (rx : Radial Q e x) :
    x=r.send x ∨ Adjoint Q e f x (r.send x) := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have ry : Radial Q e (r.send x) := re ▸ (r.radial e x).mp rx
  obtain ⟨_,ax⟩ := adjoint_exists p rx
  obtain ⟨_,ay⟩ := adjoint_exists p ry
  obtain ⟨_,xu⟩ := p.product rx ax.1
  obtain ⟨_,yv⟩ := p.product ry ay.1
  obtain rfl := (marks_origin h g (line_pair p rx ax xu) (line_pair p ry ay yv)).mp (read x rx)
  obtain ⟨z,s⟩ := ops.sum_exists p.origin (.inl rfl) rx
  have t := mirror_sum re rf s
  rw [re] at t
  obtain ⟨_,_,_,tx,ex,nx,zx⟩ := mirror_expand p ax xu s
  obtain ⟨_,_,_,ty,ey,ny,zy⟩ := mirror_expand p ay yv t
  obtain rfl := (marks_origin h g zx zy).mp (read z s.1)
  obtain rfl := ops.cancel p.origin (ops.commute p.origin nx) (ops.commute p.origin ny)
  obtain rfl := ops.cancel p.origin ex ey
  exact central_roots p (fun m => c m) ⟨_,_,_,_,ax,ay,xu,yv,tx,ty⟩

#print axioms OneReading
#print axioms mirror_sum
#print axioms mirror_expand
#print axioms mirror_branch

/- A fixed axial point and a point travelling to its adjoint cannot
   both differ from their own adjoints. Test their sum. -/
theorem mirror_fixed (p : Spine Q e f o) (re : r.send e=e) (rf : r.send f=f)
    (branch : ∀ t, Radial Q e t → t=r.send t ∨ Adjoint Q e f t (r.send t))
    (ax : Adjoint Q e f x u) (fix : x=r.send x) (ry : Radial Q e y) :
    x=u ∨ y=r.send y := by
  rcases branch y ry with eq|ay
  · exact .inr eq
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨z,s⟩ := ops.sum_exists p.origin ax.radial ry
  have t := mirror_sum re rf s
  rw [← fix] at t
  rcases branch z s.1 with eq|az
  · exact .inr (ops.cancel p.origin s (eq.symm ▸ t))
  obtain ⟨_,k⟩ := ops.sum_exists p.origin ax.1 ay.1
  have eq := adjoint_unique p (ax.add p ay s k) az
  exact .inl (ops.cancel p.origin (ops.commute p.origin t) (ops.commute p.origin (eq ▸ k)))

theorem mirror_axis_action (p : Spine Q e f o) (re : r.send e=e) (rf : r.send f=f)
    (moved : ∃ z, r.send z ≠ z)
    (branch : ∀ t, Radial Q e t → t=r.send t ∨ Adjoint Q e f t (r.send t))
    (rx : Radial Q e x) : Adjoint Q e f x (r.send x) := by
  rcases branch x rx with eq|a
  · obtain ⟨_,ax⟩ := adjoint_exists p rx
    obtain ⟨z,mz⟩ := moved
    obtain ⟨a,b,g⟩ := p.cover z
    rcases mirror_fixed p re rf branch ax eq g.1 with rfl|fa
    · exact eq ▸ (show Adjoint Q e f x x from ax)
    rcases mirror_fixed p re rf branch ax eq g.2.1 with rfl|fb
    · exact eq ▸ (show Adjoint Q e f x x from ax)
    have gz := (r.grid e f a b z).mp g
    rw [re,rf,← fa,← fb] at gz
    exact False.elim (p.thin (p.labels gz g) mz)
  exact a

theorem one_reading_twin (h : FactorGeometry Q e f o) (c : Abelian Q e f)
    (g : RowGraph Q e f o A) (test : OneReading Q e f o A) :
    TwinRepresentative Q e f := by
  obtain ⟨r,re,rf,moved,read⟩ := test
  have branch := fun t => mirror_branch (x:=t) h c g re rf read
  have image := fun t => mirror_axis_action (x:=t) h.spine re rf moved branch
  refine ⟨r.send,r.inj,r.onto,rf,?_⟩
  intro x
  obtain ⟨a,b,gx⟩ := h.spine.cover x
  have gy := (r.grid e f a b x).mp gx
  rw [re,rf] at gy
  exact ⟨_,_,_,_,gx,gy,image a gx.1,image b gx.2.1⟩

#print axioms mirror_fixed
#print axioms mirror_axis_action
#print axioms one_reading_twin

theorem twin_reading (h : FactorGeometry Q e f o) (c : Abelian Q e f)
    (g : RowGraph Q e f o A) (t : Three Q e f i) (twin : TwinRepresentative Q e f) :
    OneReading Q e f o A := by
  have p := h.spine
  obtain ⟨u,inj,onto,uf,action⟩ := twin
  let r : Relabel Q Q := ⟨u,inj,onto,fun x y => (action x).respects p c (action y)⟩
  have ue := adjoint_unique p ((action e).axis p (.inl rfl)) (adjoint_unit p)
  refine ⟨r,ue,uf,⟨i,?_⟩,?_⟩
  · obtain ⟨j,opp,conj⟩ := t.point.finite.reverseImag
    have eq := adjoint_unique p ((action i).axis p conj.1) ((conjugate_iff p h.anchor).mp conj)
    intro fixed
    have ji : j=i := eq.symm.trans fixed
    exact t.imag_nonzero (p.double_zero (ji ▸ opp))
  intro x rx
  have a := (action x).axis p rx
  exact ((marks_adjoint h g c rx a.1).mpr (.inr a)).1

theorem twin_one_reading_iff (s : OrbitSource K e f o)
    (grid : Restore (meaning (Links K) e f i) 1) (g : RowGraph (Links K) e f o A) :
    TwinRepresentative (Links K) e f ↔ OneReading (Links K) e f o A := by
  have h := s.diagonal.tests.1.geometry
  have c : Abelian (Links K) e f := s.diagonal.order
  exact ⟨fun t => twin_reading h c g ((restore_grid_source_iff s t).mp grid).geometry t,
    one_reading_twin h c g⟩

theorem twin_quadrance_iff (s : OrbitSource K e f o)
    (grid : Restore (meaning (Links K) e f i) 1) :
    TwinRepresentative (Links K) e f ↔
      OneReading (Links K) e f o (RowQuadrance (Links K) e f o) :=
  twin_one_reading_iff s grid (.inl (fun _ _ _ => Iff.rfl))

#print axioms twin_reading
#print axioms twin_one_reading_iff
#print axioms twin_quadrance_iff
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
