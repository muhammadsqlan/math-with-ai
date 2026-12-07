# An obstruction to folding a Ferrers diagram onto a cube

The result relates cube folding to the geometry of the northeast corner of the tight bounding box. An exact enumerator checks the finite configurations.

Open Math 1117 · Geometry

## Read

- [Mathematical exposition](EXPOSITION.md)
- [All research files](research)

## Lean source

In the discrete grid model, covering all six cube faces forces width and height at least four and excludes the cell three positions from each bound.

- [FerrersCube.lean](lean/FerrersCube.lean)

A later independent review reports both directions for a continuous cube-surface blueprint. The physical folding step invokes a published theorem.

## Reproduce the calculation

From the repository root, run

```sh
python3 -B results/1117/research/math_check.py
```

## References

- [DOI 10.1016/j.comgeo.2020.101700](https://doi.org/10.1016/j.comgeo.2020.101700)
- [DOI 10.20382/jocg.v16i1a17](https://doi.org/10.20382/jocg.v16i1a17)
- [arXiv 2402.14965v1](https://arxiv.org/pdf/2402.14965v1#page=34)

[Full catalog](../../CONTENTS.md) · [Verification guide](../../docs/verification.md)
