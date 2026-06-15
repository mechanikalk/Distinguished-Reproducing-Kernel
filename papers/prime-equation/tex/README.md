# TeX Source: Gaussian-Rational Arithmetic Nodes in CH2

This directory contains the active CH2-first manuscript source:

- `main.tex`

The generated draft PDF is:

- `../pdf/Prime_Nodes_in_CH2.pdf`

The local playground script is:

- `../scripts/ch2_prime_equation.py`
- `../scripts/euler_reproduction_cycle_probe.py`

The Euler-factor cycle probe note is:

- `../euler-reproduction-cycle.md`

Example commands:

```bash
python3 papers/prime-equation/scripts/ch2_prime_equation.py --nth-rational 10
python3 papers/prime-equation/scripts/ch2_prime_equation.py --nth-rational 1000000
python3 papers/prime-equation/scripts/ch2_prime_equation.py --nth-gaussian 10
python3 papers/prime-equation/scripts/ch2_prime_equation.py --tau 1+i
python3 papers/prime-equation/scripts/ch2_prime_equation.py --repl
python3 papers/prime-equation/scripts/euler_reproduction_cycle_probe.py suite
```

Older preserved PDF artifacts remain:

- `../pdf/The_Prime_Equation.pdf`
- `../pdf/The_Prime_Equation_CH2.pdf`

The active manuscript direction is:

```text
CH2 ball model
-> Gaussian-rational kernel nodes
-> CH2 kernel nodes with denominator gap
-> denominator projection
-> prime equation as the 1-and-2 denominator test
-> Gaussian atoms as projected solutions
-> Euler product as spectral packaging
-> Dedekind-zeta spectral interface
-> rational-prime shadows
-> ordinary zeta as trivial-character projection
-> Riemann projection theorem
```

The key manuscript shift is that the paper starts only with CH2.  DRK and FPL
are discussed at the end as motivation for why CH2 is expected to be the right
geometry, not as opening premises for the prime equation.
