#!/usr/bin/env python3
"""Reproduce the boundary-load radius-selection table.

The script intentionally keeps the calibration inputs visible. It is not part
of the formal theorem spine; it checks the numerical consequences of the
Planck-normalized boundary-load assumption used in the paper.
"""

from __future__ import annotations

from math import pi


C = 299_792_458.0
HBAR = 1.054_571_817e-34
G = 6.674_30e-11
MPC = 3.085_677_581_491_3673e22
LY = 9.460_730_472_5808e15

H0_KM_S_MPC = 67.4
R_OBS_GLY = 46.5
OMEGA_M = 0.315
H = 0.674
OMEGA_B_H2 = 0.0224


def planck_load_density() -> float:
    return C**7 / (HBAR * G**2)


def critical_density() -> float:
    h0_si = H0_KM_S_MPC * 1000.0 / MPC
    return 3.0 * h0_si**2 / (8.0 * pi * G)


def observable_radius_m() -> float:
    return R_OBS_GLY * 1.0e9 * LY


def sphere_mass(density: float, radius: float) -> float:
    return density * (4.0 * pi / 3.0) * radius**3


def selected_radius(mass: float, eta: float = 1.0) -> float:
    energy = mass * C**2
    tau_p = planck_load_density()
    return (energy / (2.0 * pi**2 * eta * tau_p)) ** (1.0 / 3.0)


def main() -> None:
    rho_c = critical_density()
    m_crit = sphere_mass(rho_c, observable_radius_m())
    omega_b = OMEGA_B_H2 / H**2
    rows = [
        ("critical-density equivalent", m_crit),
        ("total matter", OMEGA_M * m_crit),
        ("baryons only", omega_b * m_crit),
    ]

    print(f"tau_P = {planck_load_density():.6e} J/m^3")
    print(f"rho_c = {rho_c:.6e} kg/m^3")
    print()
    print(f"{'target':32s} {'mass kg':>16s} {'R_c fm':>12s}")
    for label, mass in rows:
        rc_fm = selected_radius(mass) / 1.0e-15
        print(f"{label:32s} {mass:16.6e} {rc_fm:12.3f}")


if __name__ == "__main__":
    main()
