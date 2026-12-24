# Attribution & Provenance

- **Problem**: Erdős Problem #988 (`JSP-000821`), proposed by Paul Erdős (1964).
- **Mathematical Solvers**:
  - Wolfgang M. Schmidt, *Irregularities of distribution. IV*, Inventiones Mathematicae **7** (1969), 55–82 (<https://doi.org/10.1007/bf01418774>) — original proof of unboundedness of spherical cap discrepancy.
  - József Beck, *Sums of distances between points on a sphere—an application of the theory of irregularities of distribution to discrete geometry*, Mathematika **31** (1984), 33–41 — sharp $N^{1/4}$ quantitative lower bound on $S^2$.
  - Exposition of Stolarsky's invariance principle and elementary binomial-moment discrepancy bounds consulted from published mathematical papers: K. B. Stolarsky (*Proc. Amer. Math. Soc.* **41** (1973), 575–582), J. S. Brauchart & J. Dick (*Proc. Amer. Math. Soc.* **141** (2013), 2085–2096, `arXiv:1101.4448`), and D. Bilyk & J. S. Brauchart (`arXiv:2502.15984`, 2025).
- **Lean 4 Formalization Author**: Yohsuke Takahashi (`@YOHSUKE-TAKAHASHI`), Lean 4 (`v4.33.1`) formalization.
  - `Jsp000821.lean`: AI-assisted with Gemini. To the author's knowledge, no third-party Lean proof source was read, adapted, or copied for this file.
  - `Strengthened.lean`: a later supplement, developed with OpenAI dot assistance. Its working notes cite the `plby/lean-proofs` file listed below and its constant 512 for comparison. The shifted kernel `((1 + ⟪x, y⟫) / 2)^m` and the diagonal bound used in the supplement also appear in that file.
- **Earlier Lean formalization**: [`plby/lean-proofs`](https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos988.lean), `Erdos988.erdos_988`, first committed there on 2026-08-17 (formal authors listed as Codex and GPT-5.6 Sol). It is acknowledged as earlier work.
