import thermal.ReturnCeiling

/-! The singleton test supplies a visible entry in every row and two distinct
points. Under the return equation these give all addresses and nonconstant
incidence. The first reduction needs no prior contact, origin, constant row or radial
orbit. A second reduction uses one distinguishing contact per active
axial point in place of the orbit and separation conditions. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release

variable {X : Type} {K : X → X → X → Prop} {e f o : X}

/-- The comparison of a singleton with itself admits a value outside it. -/
def Advances (K : X → X → X → Prop) := ∀ x, ∃ y, K x x y ∧ y≠x

/-- Neither diagonal coverage nor novelty in every row is needed for this direction. -/
theorem from_rows (g : OrbitEquation K e f o)
    (rows : ∀ x, ∃ y z, K x y z) (many : ∃ x y : X, x≠y)
    (cover : AxisCover K e o) (sep : OrbitSeparated K e)
    (orient : RawOrient K e) (swap : RawSwap K e f) : ReturnsAt K e f o := by
  have addr : ∀ x, Address K e x := by
    intro x
    obtain ⟨y,z,k⟩ := rows x
    exact ((g.read x y z).mp k).1
  have path : PathEquation K e f o (JointStop K e f o) := g
  have pop : Seed.Populated K := ⟨e,rows e⟩
  have s := g.productive.mp pop
  exact g.derive pop ⟨cover,fun _ _ => g.radial s sep⟩
    (orient.lift path addr) (swap.lift path addr) (g.varies s many)

theorem derive (g : OrbitEquation K e f o) (step : Advances K)
    (cover : AxisCover K e o) (sep : OrbitSeparated K e)
    (orient : RawOrient K e) (swap : RawSwap K e f) : ReturnsAt K e f o := by
  obtain ⟨y,_,ne⟩ := step e
  exact from_rows g (fun x => ⟨x,(step x).imp fun _ h => h.1⟩)
    ⟨y,e,ne⟩ cover sep orient swap

/-- Every aligned point outside the exceptional nonpartner o is the
    unique aligned neighbor of some paired probe. The probe is required
    to be a partner of e. Its neighbor need not be given as a partner. -/
def ContactTest (K : X → X → X → Prop) (e o : X) :=
  ∀ x, Aligned (Links K) e x →
    (x=o ∧ ¬ Partner K e x) ∨
      ∃ t, Partner K e t ∧ Links K x t ∧
        ∀ y, Aligned (Links K) e y → Links K y t → y=x

/-- Move a single edge from the unit to the desired probe. The opposite
    leg of the paired action lands at the unique aligned neighbor. -/
theorem ContactTest.axis (test : ContactTest K e o) : AxisOrbit K e o := by
  have self := pair_self K e
  obtain ⟨u,pu,eu,_⟩ := (test e self.aligned).resolve_left (fun z => z.2 self)
  constructor
  · intro x ax
    rcases test x ax with h|⟨t,⟨_,_,m,et⟩,_,only⟩
    · exact .inl h.1
    obtain ⟨y,uy⟩ := m.2.1.1 u
    have py := pair_then pu (show Partner K u y from ⟨_,_,m.swap,uy⟩)
    exact .inr ((only y py.aligned (links_swap ((m.link et uy).mp eu))) ▸ py)
  intro x y px py
  obtain ⟨t,_,yt,only⟩ := (test y py.aligned).resolve_left (fun z => z.2 py)
  obtain ⟨a,ra,row⟩ := (pair_then (pair_back px) py).aligned
  obtain ⟨b,rb,h⟩ := py.aligned
  have aa : Aligned (Links K) e a := ⟨b,rb,fun w => (h w).trans (row w).symm⟩
  exact (only a aa ((row t).mpr yt)) ▸ ra

theorem contacts (r : ReturnsAt K e f o) : ContactTest K e o := by
  intro x ax
  have p := r.spine
  have d := links_tests r.datum
  have cover := r.1.2.2.1.1
  rcases cover x ax with eq|px
  · exact .inl ⟨eq,fun u => u.live r.active (eq.symm ▸ p.origin)⟩
  have rx := (p.aligned_axis x).mp ax
  obtain ⟨t,rt,k⟩ := Marks.total d rx
  have edge := k.resolve_right (fun h => px.live r.active h.1)
  have pt := (cover t ((p.aligned_axis t).mpr rt)).resolve_left
    (fun eq => p.origin x (links_swap (eq ▸ edge)))
  exact .inr ⟨t,pt,edge,fun y ay yt => Marks.unique d rt ((p.aligned_axis y).mp ay) rx
    (.inl (links_swap yt)) (.inl (links_swap edge))⟩

/-- With the one-contact test, the only use of novelty is to exclude
    a singleton. Existence of one edge already supplies every address. -/
theorem contact_iff : ReturnsAt K e f o ↔
    OrbitEquation K e f o ∧ (∃ x y : X, x≠y) ∧ ContactTest K e o ∧
    RawOrient K e ∧ RawSwap K e f := by
  refine ⟨fun r => ⟨r.2,(orbit_reduction.mp r).1,contacts r,r.rawOrient,r.rawSwap⟩,?_⟩
  rintro ⟨g,many,test,orient,swap⟩
  have self := pair_self K e
  obtain ⟨_,_,edge,_⟩ := (test e self.aligned).resolve_left (fun z => z.2 self)
  have path : PathEquation K e f o (JointStop K e f o) := g
  have addr := contact_addresses path edge
  have pop : Seed.Populated K := edge.elim
    (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  exact orbit_reduction.mpr ⟨many,pop,test.axis,orient.lift path addr,swap.lift path addr,g⟩

theorem from_contacts (g : OrbitEquation K e f o) (step : Advances K)
    (test : ContactTest K e o) (orient : RawOrient K e) (swap : RawSwap K e f) :
    ReturnsAt K e f o := by
  obtain ⟨y,_,ne⟩ := step e
  exact contact_iff.mpr ⟨g,⟨y,e,ne⟩,test,orient,swap⟩

#print axioms Advances
#print axioms from_rows
#print axioms derive
#print axioms ContactTest
#print axioms ContactTest.axis
#print axioms contacts
#print axioms contact_iff
#print axioms from_contacts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
