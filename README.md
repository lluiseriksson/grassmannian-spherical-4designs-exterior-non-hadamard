# John–Barthe Whitening, Unconditional Schur–Welch Extremality of Spherical 4-Designs on Real Grassmannians, and Divergent Non-Hadamard Ceilings on Higher Exterior Powers

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete 5-layer formally and computationally verified artifact accompanying the paper by **Lluis Eriksson** (2026).

## Main Results

1. **Universal $\mathrm{SL}(k, \mathbb{R})$ John–Barthe Whitening Reduction (Theorem 2.1):** For all $k \ge 1$ and $m \ge k$, minimizing $F(A) = \sum_{i=1}^m (r_i^T A r_i)^2$ over $A \in \mathrm{Sym}^+(k)$, $\det A = 1$ reduces the Grassmannian Plücker $\ell^4$ problem to isotropic probability measures on $S^{k-1}$:
   $$\|u_1 \wedge \dots \wedge u_k\|_4^4 \ge \frac{k^{2k}}{k!\,m^k} \inf_{\substack{\mu \in \mathcal{P}(S^{k-1}) \\ \mathbb{E}_\mu[xx^T] = \frac{1}{k}I_k}} \mathbb{E}_{\mu^{\otimes k}}\bigl[\det(x_1,\dots,x_k)^4\bigr].$$
2. **All-$k$ Quadratic Stability & Unconditional Schur–Welch Extremality on $S^2$ and $\mathrm{Gr}(3, \mathbb{R}^m)$ (Lemma 3.1, Theorem 3.3, Proposition 3.4):**
   - Exact Gram–Schmidt telescoping Haar moment $E_k = \frac{k!(k+2)!}{2 k^k (k+2)^k}$ and universal quadratic stability $c_2(k)/E_k = \frac{k+2}{2k^2(k+1)} > 0$ for all $k \ge 2$.
   - Purely rational $\mathrm{SO}(3)$-Schur slice identity $\|M_u\|_F^2 = \frac{572}{245}\|u\|_F^2$ on $\mathcal{H}_4(\mathbb{R}^3)$ (verified via 5 sparse nonzero pairs on $u_5 = z(x^3-3xy^2)$) + Welch bound $\|H_4\|_F^2 \le \frac{54}{5}$ closing the rational gap $1144 < 1323$, proving unconditionally
     $$\mathbb{E}_{\mu^{\otimes 3}}[\det(x,y,z)^4] \ge \frac{8}{75}, \qquad \min_{U \in \mathrm{Gr}(3, \mathbb{R}^m)} \|u_1 \wedge u_2 \wedge u_3\|_4^4 \ge \frac{324}{25\,m^3}.$$
   - Equality iff $U$ yields a projective $2$-design (= antipodal spherical $5$-design) on $S^2$: saturated over $\mathbb{Q}(\sqrt{5})$ by the icosahedron ($m=6$, $\frac{3}{50}$), dodecahedron ($m=10$, $\frac{81}{6250}$), icosidodecahedron ($m=15$, $\frac{12}{3125}$), and $m=9$ ($\frac{4}{225}$); solved exactly below the DGS bound via Hodge duality ($m=3,4,5 \mapsto 1, \frac{1}{4}, \frac{3}{25}$); strictly obstructed with non-equinorm symmetry breaking at $m \in \{7, 8\}$.
3. **Universal Design Constant $C_k$, $D_4$ 24-Cell Saturation, and Divergent $\Theta(k^2)$ Non-Hadamard Ceilings (Theorem 4.1, Corollary 4.2):**
   - Exact $D_4$ 24-cell saturation at $k=4, m=12$: $\|u_1\wedge u_2\wedge u_3\wedge u_4\|_4^4 = \frac{5}{1458} = C_4/12^4$.
   - On $\Lambda^3(\mathrm{O}(m))$: $\|\Lambda^3(Q)\|_4^4 \ge \frac{54}{25}(1-\frac{1}{m})(1-\frac{2}{m}) \to 2.16 > \frac{3}{2} > 1$, separating $\Lambda^3(\mathrm{O}(6)) \subset \mathrm{O}(20)$ from $H_{20}/\sqrt{20}$ ($\frac{6}{5} > 1$), while $C_k/k! \sim \frac{k^2}{2e^2} \to \infty$.
4. **Higher-Exterior Weighing Laws & Coupled Trace Identity (Theorems 5.1, 5.2, 5.3):**
   - Exhaustive $\{\pm 1\}^{3\times 3}$ minor parity ($\det \in \{0, \pm 4\}$) $\implies \Lambda^3(H_m/\sqrt{m}) = \frac{4}{m^{3/2}}W\bigl(\binom{m}{3}, \frac{m^3}{16}\bigr)$ with universal $100/81$ excess above the design floor.
   - All-$k$ Grover $\Lambda^k(G_m)$ norm laws and twin infinite weighing families $\Lambda^k(G_{2k}) = \frac{1}{k}W\bigl(\binom{2k}{k}, k^2\bigr)$ and $\Lambda^k(G_{2k+2}) = \frac{1}{k+1}W\bigl(\binom{2k+2}{k}, (k+1)^2\bigr)$.
   - Exact coupled exterior-square trace identity $2\|\Lambda^2(Q)\|_4^4 = (\|Q\|_4^4)^2 - 4\operatorname{Tr}((Q^{\circ 3}Q^T)^2) + 3\|Q^{\circ 2}(Q^{\circ 2})^T\|_F^2$ for arbitrary $Q \in \mathbb{R}^{m\times m}$.

## 5-Layer Verification Suite

- **Layer 1 (`verify_grassmannian_4designs_exterior.py`):** AST-pure (`0 float`, `0 complex`, `0 ast.Div`) exact-$\mathbb{Q}/\mathbb{Q}(\sqrt{5})$ verifier (`16/16 PASS`) emitting `MANIFEST.json`.
- **Layer 2 (`lean/GrassmannianSphericalDesigns.lean`):** Standalone zero-import constructive Lean 4.36.0 (`36` theorems, `-DwarningAsError=true`, `0 sorryAx`, `0 Classical.choice`).
- **Layer 3 (`tests/test_adversarial.py`):** Adversarial `pytest` suite covering numerical Grassmannians, John–Barthe whitening, Hodge duality, $D_4$ 24-cell, Hadamard/Grover exterior powers, coupled trace identity, every manuscript table entry, and Lean source integrity.
- **Layer 4 (`scripts/generate_figures.py`):** 3× 300-DPI STIX publication figures (`paper/figures/`).
- **Layer 5 (`paper/main.tex`, `paper/references.bib`):** 100% self-contained LaTeX manuscript compiling cleanly with `0` overfull boxes and `0` warnings.
