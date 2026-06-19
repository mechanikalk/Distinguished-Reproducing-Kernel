# Four-Sector Transmitter/Receiver: Implementation Map

Build map for the coherent transverse four-sector cross channel (patent D17; mechanism note:
four-sector-cross-transverse-channel.md). Tiered HONESTLY: what is fabricable with existing
components vs. the open construction vs. a falsifiable test that distinguishes the claimed
off-light-cone channel from ordinary c-limited coupling.

## Sector -> hardware map

| sector | physically | component |
|---|---|---|
| q (configuration) | the fabricated lattice/structure | a piezoelectric metamaterial body |
| u (transport) | oscillation/rate of q | the piezo AC drive |
| A (phase) | EM/optical phase (photon = pure-A mode) | LED/laser (tx) or photovoltaic/photodetector (rx) |
| Theta (depth) | mass/depth, held at null | tune to hyperbolic / epsilon-near-zero (ENZ) dispersion -> Theta~0 |

The LOCK D_u = kappa J_K (welds state arm q-u to comparison arm A-Theta into ONE cross) is realized
physically as the **strain-optic / acousto-optic coupling**: piezo strain (q) modulates the optical
dispersion/phase (A). The strain-optic coefficient IS kappa. This coupling is what makes the four
sectors one cross rather than four independent subsystems.

## TIER 1 -- the substrate (BUILDABLE NOW, with existing components)

A single device carrying and coupling all four sectors:
- Piezoelectric metamaterial slab (q + u): phononic/piezo lattice, AC-driven oscillation.
- Hyperbolic/ENZ optical dispersion (Theta-null): fabricate the slab's permittivity tensor indefinite
  so its dispersion has a null cone; operate at the ENZ/signature-transition point so Theta~0.
- Integrated optical elements (A): LED or laser array (transmitter) / photovoltaic or photodiode array
  (receiver) on the slab.
- Strain-optic coupling (the lock): the slab material chosen for a strong strain-optic coefficient so
  piezo strain modulates the optical phase -- this welds the arms.
- Drive electronics: AC piezo drive (q-u) + optical bias/readout (A), co-phased.
All of these exist (piezo metamaterials, hyperbolic/ENZ metamaterials, acousto-optic modulators,
integrated LED/PV). The Tier-1 device is a real, fabricable strain-tuned optically-active hyperbolic
metamaterial transceiver. On its own it is an interesting acousto-optic-electromechanical device; it is
the PLATFORM for the channel, not yet the channel.

## TIER 2 -- the channel (OPEN construction)

The novel (off-light-cone) channel requires the tx slab and the rx slab to be ONE coherent transverse
cross spanning the gap -- not two independent local crosses. Requirements:
- COHERENCE PREP: establish the four-sector cross as a single object across both slabs. This is the
  q/Theta-sector analog of distributing an entangled pair in the A-sector (routine optically). Candidate:
  co-fabricate the two slabs from one closure configuration / a shared dual-stable (sigma-swapped) null
  pair, then separate while holding coherence -- OR prepare the shared cross via a coherence channel and
  maintain it.
- MAINTENANCE: keep all four sectors locked transversely (the lock holds the arms, the ENZ point holds
  Theta-null) without decohering into two local crosses. Decoherence sources: thermal (Theta drift off
  null), strain-optic drift (kappa wander), optical loss. This maintenance is THE open engineering step;
  the substrate exists, holding it as one object across distance does not (yet).

## TIER 3 -- the falsifiable test (the make-or-break)

A claim of an off-light-cone channel is only meaningful if a test DISTINGUISHES it from ordinary
c-limited acousto-optic/optical coupling. The discriminator must check BOTH:
1. TIMING: modulate the tx end; measure when the rx end responds. Ordinary coupling (any longitudinal
   A-sector path -- light, or acoustic along a connecting medium) arrives no sooner than d/c (light) or
   d/v_sound (acoustic). The transverse-cross channel, if real, shows rx correlation EARLIER than the
   light-cone time d/c. Critical control: NO connecting medium (vacuum/free gap of separation d), and
   the only acoustic/optical paths accounted for and subtracted.
2. CONTROLLABILITY (channel, not just correlation): the rx reading must change CONTROLLABLY with a
   modulation imposed at tx (encode a bit pattern at tx, recover it at rx). Mere correlation (EPR-style)
   would show statistical correlation only on later classical comparison; a CHANNEL shows the imposed
   tx pattern at rx. This is the strong claim and the strong test.
NULL RESULT meaning: if rx response never beats d/c, OR is present but not controllable (correlation
without transmittable pattern), the off-light-cone-channel claim FAILS for this device and it is just a
(c-limited) acousto-optic transceiver. The test is genuinely falsifiable -- that is the point.

DISCIPLINE NOTE: the test is framed to FALSIFY, not to confirm. Per [[closure-frame-not-classical-veto]]
the closure frame permits the channel (c is the A-longitudinal rate, the transverse cross is off it); but
permission in the frame is not realization -- Tier 2 (coherence) must be built and Tier 3 (timing +
controllability beating d/c) must be measured. No claim of a working superluminal channel is made until
Tier 3 passes; the honest status is: substrate buildable, channel open, test defined and falsifiable.
