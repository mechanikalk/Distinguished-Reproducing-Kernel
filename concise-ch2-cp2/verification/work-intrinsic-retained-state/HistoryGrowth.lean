import TempReturn
/-! The retained stages are finite and every first appearance at step n+1
    lies strictly above the recovered numeral n. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times Numeral)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

variable {S : X → Prop} {n : Nat}
open Growth

theorem stage_max (law : ReturnsAt K e f o) (n : Nat) :
    ∃ m, Growth.Stage K n m ∧ ∀ x, Growth.Stage K n x →
      Mark (Links K) e x ∧ NormBelow (Links K) e f x m := by
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry law
  induction n with
  | zero =>
    refine ⟨o,p.origin,?_⟩
    intro x hx
    obtain rfl := p.pin (show Origin (Links K) x from hx)
    exact ⟨Mark.zero p.origin,norm_refl p (zero_axis p.origin)⟩
  | succ n ih =>
    obtain ⟨m,sm,top⟩ := ih
    obtain ⟨w,d,mw,lt,all⟩ := Growth.bound p anc ab (top m sm).1
    refine ⟨w,Or.inr ⟨m,m,sm,sm,(ag _ _ _).mpr d⟩,?_⟩
    intro z hz
    change Growth.Step K (Growth.Stage K n) z at hz
    rcases hz with old|⟨x,y,hx,hy,k⟩
    · exact ⟨(top z old).1,norm_trans p anc (top z old).2 ((norm_test p anc _ _).mp lt.1)⟩
    exact all x y z (top x hx).1 (top y hy).1 (top x hx).2 (top y hy).2 ((ag _ _ _).mp k)

theorem listed_next (law : ReturnsAt K e f o) (fs : Growth.Listed S) :
    Growth.Listed (Growth.Step K S) := by
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry law
  have row (x : X) (B : X → Prop) (fb : Growth.Listed B) :
      Growth.Listed (fun z => B z ∨ ∃ y, S y ∧ K x y z) := by
    apply Growth.collect (K x) fs fb
    intro y C fc
    obtain ⟨u,ru,d,only⟩ := Polar.dual_value p anc ab true x y
    apply Growth.replace (Growth.add_label p ru fc)
    intro z
    exact ⟨fun v => v.imp id (fun k => only _ ((ag _ _ _).mp k)),
      fun v => v.imp id (fun (h : z=u) => h.symm ▸ (ag x y u).mpr d)⟩
  apply Growth.replace (Growth.collect (fun x z => ∃ y, S y ∧ K x y z) fs fs row)
  intro z
  constructor
  · rintro (sz|⟨x,y,sx,sy,k⟩)
    · exact .inl sz
    exact .inr ⟨x,sx,y,sy,k⟩
  rintro (sz|⟨x,sx,y,sy,k⟩)
  · exact .inl sz
  exact .inr ⟨x,y,sx,sy,k⟩

theorem stage_listed (law : ReturnsAt K e f o) (n : Nat) : Growth.Listed (Growth.Stage K n) := by
  induction n with
  | zero =>
    have p := (Release.geometry law).1
    have init : ∀ x, Growth.Stage K 0 x ↔ x=o :=
      fun _ => ⟨fun h => p.pin h,fun h => h.symm ▸ p.origin⟩
    exact ⟨_,FiniteSites.empty.insert (x:=o) (fun f => f),
      fun x => ⟨fun v => .inr ((init x).mp v),fun v => (init x).mpr (v.elim False.elim id)⟩⟩
  | succ _ ih => exact listed_next law ih

theorem stage_test (law : ReturnsAt K e f o) (n : Nat) (rx : Radial (Links K) e x) :
    Growth.Stage K n x ∨ ¬ Growth.Stage K n x := by
  have p := (Release.geometry law).1
  obtain ⟨U,fu,h⟩ := stage_listed law n
  obtain ⟨_,_,top⟩ := stage_max law n
  rcases fu.find (fun y => y=x)
      (fun y hy => axis_split p (top y ((h y).mpr hy)).1.radial rx) with ⟨y,hy,rfl⟩|no
  · exact .inl ((h y).mpr hy)
  exact .inr (fun hx => no x ((h x).mp hx) rfl)

/-- Unless the comparison returned the unit, both factors are at least
    one. Thus the output dominates the successor of either input. -/
theorem product_bound (law : ReturnsAt K e f o) (mx : Mark (Links K) e x)
    (my : Mark (Links K) e y) (k : K x y z) (ne : z ≠ e) :
    ∃ a b, NormBelow (Links K) e f x a ∧ NormBelow (Links K) e f y a ∧
      Plus (Links K) e f e a b ∧ NormBelow (Links K) e f b z := by
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry law
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨a,xy⟩ := p.product mx.radial my.radial
  have nz : ¬ Origin (Links K) a := by
    intro ha
    have aa : Plus (Links K) e f e a e := ops.plus_zero (.inl rfl) ha
    have ee : Times (Links K) e f e e e := p.unit_left (.inl rfl)
    have r := (Growth.evaluate p mx my xy aa ee ee).1
    exact ne (datum_functional law.datum _ _ _ _ k ((ag _ _ _).mpr r))
  have positive (t : X) (mt : Mark (Links K) e t) (nt : ¬ Origin (Links K) t) :
      NormBelow (Links K) e f e t := by
    obtain ⟨b,mb,step⟩ := (Seed.mark_cases mt).resolve_left nt
    exact ⟨b,nonnegative p anc mb,ops.commute p.origin
      ((p.incidence.projective_plus p.moves _ _ _).mp step)⟩
  have xa := norm_mul p (unit_central ab) (nonnegative p anc mx) (p.unit_right mx.radial)
    xy (positive y my (Temperature.live_right p xy nz))
  have ya := norm_mul p (unit_central ab) (nonnegative p anc my) (p.unit_right my.radial)
    (ab xy) (positive x mx (Temperature.live_right p (ab xy) nz))
  obtain ⟨b,inc⟩ := ops.sum_exists p.origin (a:=e) (.inl rfl) (product_axis xy)
  obtain ⟨c,bb⟩ := p.product inc.1 inc.1
  obtain ⟨d,cb⟩ := p.product (product_axis bb) inc.1
  have ma := mark_mul p mx my xy
  have mb := mark_add p (depth_unit p) ma inc
  have mc := mark_mul p mb mb bb
  have value := (Growth.evaluate p mx my xy inc bb cb).1
  have dz := datum_functional law.datum _ _ _ _ ((ag _ _ _).mpr value) k
  have cd := norm_mul p (unit_central ab) (nonnegative p anc mc)
    (p.unit_right mc.radial) cb ⟨a,nonnegative p anc ma,inc⟩
  exact ⟨a,b,xa,ya,inc,dz ▸ norm_trans p anc (increase p anc ab mb bb) cd⟩

theorem fresh_bound (law : ReturnsAt K e f o) (idx : Numeral (Links K) e f n m)
    (hx : Growth.Stage K (n+1) x) (fresh : ¬ Growth.Stage K n x) : NormLess (Links K) e m x := by
  obtain ⟨p,anc,_,_⟩ := Release.geometry law
  have ops := Seed.moves p.incidence p.moves
  induction n generalizing x m with
  | zero =>
    change Growth.Step K (Growth.Stage K 0) x at hx
    rcases hx with old|⟨a,b,ha,hb,k⟩
    · exact (fresh old).elim
    have ao := p.pin (show Origin (Links K) a from ha)
    have bo := p.pin (show Origin (Links K) b from hb)
    subst a
    subst b
    have xe := datum_functional law.datum _ _ _ _ k (law.1.1 o)
    subst x
    have inc := ops.commute p.origin (ops.plus_zero (a:=e) (.inl rfl) idx)
    exact ⟨(norm_test p anc _ _).mpr ⟨e,unit_square p,inc⟩,(norm_strict p inc).mpr p.unit⟩
  | succ n ih =>
    obtain ⟨r,nr,step⟩ := idx
    change Growth.Step K (Growth.Stage K (n+1)) x at hx
    rcases hx with old|⟨a,b,ha,hb,k⟩
    · exact (fresh old).elim
    have so := Growth.later (Nat.zero_le n) (show Growth.Stage K 0 o from p.origin)
    have he : Growth.Stage K (n+1) e := .inr ⟨o,o,so,so,law.1.1 o⟩
    have ne : x ≠ e := fun ex => fresh (ex.symm ▸ he)
    obtain ⟨_,_,top⟩ := stage_max law (n+1)
    have ma := (top a ha).1
    obtain ⟨u,v,au,bu,inc,vx⟩ := product_bound law ma (top b hb).1 k ne
    have ru : NormLess (Links K) e r u := by
      rcases stage_test law n ma.radial with oa|na
      · have nb : ¬ Growth.Stage K n b := fun ob => fresh (.inr ⟨a,b,oa,ob,k⟩)
        exact norm_strict_left p anc (ih nr hb nb) bu
      exact norm_strict_left p anc (ih nr ha na) au
    have er := ops.commute p.origin step
    have le := (norm_add_iff p er inc).mpr ((norm_test p anc _ _).mp ru.1)
    have nv : m ≠ v := fun eq => ru.2 (ops.cancel p.origin (eq ▸ er) inc)
    exact norm_strict_left p anc ⟨(norm_test p anc _ _).mpr le,nv⟩ vx

#print axioms stage_max
#print axioms listed_next
#print axioms stage_listed
#print axioms stage_test
#print axioms product_bound
#print axioms fresh_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
