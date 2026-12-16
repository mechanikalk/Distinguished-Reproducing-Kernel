import NativeIncidenceHeightPower
import NativeIncidenceHeightSym

/-! Independent changes in the two arguments preserve the pairing before
any choice of powers. Equivalent incidence therefore gives the same paired
actions and the same operations at common marks. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw

variable {X : Type} {K L : X → X → X → Prop}
variable {e f o i j k x y u v : X} {M N : X → X → Prop}

theorem OrbitSource.action_probes (s : OrbitSource K e f o)
    (h : Action K o M N) (mx : M x u) (ny : N y v) : SameProbes (Links K) x y u v := by
  have g := move_tests s.diagonal.tests s.diagonal.1.edges
  have p := g.1.geometry.spine
  have a := g.1.geometry.anchor
  have c : Abelian (KernelEdges K) e f := (dilation_abelian p a).mp g.2
  obtain ⟨_,ma⟩ := h.rows.total e
  obtain ⟨_,nb⟩ := h.cols.total e
  obtain ⟨_,adj⟩ := adjoint_exists p (p.parallel_axis h.cols h.right (.inl rfl) nb)
  have ak := h.inverse p a ma nb adj
  obtain ⟨_,rt,r,_⟩ := pair_value p x y
  obtain ⟨_,at'⟩ := p.product (product_axes ak).1 rt
  have rk := p.associate (c at') ak (p.unit_right rt)
  have b := pair_move p h.rows h.cols h.left h.right ma nb adj mx ny r at' rk
  exact probes_under s.diagonal.1.edges.reverse ((probe_equal p r b).mpr rfl)

theorem OrbitSource.action_along (s : OrbitSource K e f o) (t : OrbitSource L i j k)
    (a : Equivalent (Links K) (Links L)) (h : Action K o M N) : Action L k M N := by
  have eq : Equivalent (KernelEdges K) (KernelEdges L) := fun x y =>
    (s.diagonal.1.edges x y).symm.trans ((a x y).trans (t.diagonal.1.edges x y))
  have ko := s.site.2.2.pin ((a.origin k).mpr t.site.2.2.origin)
  subst k
  exact ⟨parallel_under eq h.rows,parallel_under eq h.cols,h.left,h.right,
    fun mx ny => t.diagonal.1.probes _ _ _ _ (probes_under a (s.action_probes h mx ny))⟩

theorem OrbitSource.same_actions (s : OrbitSource K e f o) (t : OrbitSource L i j k)
    (a : Equivalent (Links K) (Links L)) (M N : X → X → Prop) :
    Action K o M N ↔ Action L k M N :=
  ⟨s.action_along t a,t.action_along s a.reverse⟩

theorem OrbitSource.paired_probes (s : OrbitSource K e f o) (h : LinkedPair K M N)
    (mx : M x u) (ny : N y v) : SameProbes (Links K) x y u v := by
  have p := s.site.2.2
  have eq := s.diagonal.1.edges
  exact s.action_probes ⟨parallel_under eq h.parallel,parallel_under eq h.swap.parallel,
    h.fixes p.origin p.pin,h.swap.fixes p.origin p.pin,fun a b z => (h.2.2 a b z).1⟩ mx ny

theorem OrbitSource.pair_along (s : OrbitSource K e f o) (t : OrbitSource L i j k)
    (a : Equivalent (Links K) (Links L)) (h : LinkedPair K M N) : LinkedPair L M N := by
  refine ⟨power_line_along a h.1,power_line_along a h.2.1,?_⟩
  intro x y u v mx ny z
  exact ⟨t.diagonal.1.probes x y u v (probes_under a (s.paired_probes h mx ny)) z,
    t.diagonal.1.probes y x v u (probes_under a (s.paired_probes h.swap ny mx)) z⟩

theorem OrbitSource.same_pairs (s : OrbitSource K e f o) (t : OrbitSource L i j k)
    (a : Equivalent (Links K) (Links L)) (M N : X → X → Prop) :
    LinkedPair K M N ↔ LinkedPair L M N :=
  ⟨s.pair_along t a,t.pair_along s a.reverse⟩

theorem OrbitSource.same_partners (s : OrbitSource K e f o) (t : OrbitSource L i j k)
    (a : Equivalent (Links K) (Links L)) : Equivalent (Partner K) (Partner L) :=
  fun _ _ => exists_congr fun M => exists_congr fun N => and_congr (s.same_pairs t a M N) Iff.rfl

theorem OrbitSource.same_products (s : OrbitSource K e f o) (t : OrbitSource L i j k)
    (a : Equivalent (Links K) (Links L)) :
    Agree (SymmetryProduct K e o) (SymmetryProduct L e o) :=
  fun _ y _ => and_congr (a.radial e y) (or_congr Iff.rfl
    (exists_congr fun M => exists_congr fun N => and_congr (s.same_pairs t a M N) Iff.rfl))

theorem OrbitSource.same_pairings (s : OrbitSource K e f o) (t : OrbitSource L i j k)
    (a : Equivalent (Links K) (Links L)) :
    Agree (SymmetryPairing K e) (SymmetryPairing L e) := by
  intro x y z
  refine and_congr (a.radial e z) ⟨?_,?_⟩
  · intro r M N b u h mb mu
    exact (a x u).symm.trans ((r M N b u ((s.same_pairs t a M N).mpr h) mb mu).trans (a z b))
  intro r M N b u h mb mu
  exact (a x u).trans ((r M N b u ((s.same_pairs t a M N).mp h) mb mu).trans (a z b).symm)

theorem OrbitSource.same_inverses (s : OrbitSource K e f o) (t : OrbitSource L i j k)
    (a : Equivalent (Links K) (Links L)) :
    Equivalent (SymmetryInverse K e) (SymmetryInverse L e) :=
  fun _ y => exists_congr fun M => exists_congr fun N => exists_congr fun b =>
    and_congr (s.same_pairs t a M N) (and_congr Iff.rfl
      (and_congr Iff.rfl (s.same_pairings t a e b y)))

#print axioms OrbitSource.action_probes
#print axioms OrbitSource.action_along
#print axioms OrbitSource.same_actions
#print axioms OrbitSource.paired_probes
#print axioms OrbitSource.pair_along
#print axioms OrbitSource.same_pairs
#print axioms OrbitSource.same_partners
#print axioms OrbitSource.same_products
#print axioms OrbitSource.same_pairings
#print axioms OrbitSource.same_inverses
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
