# FormalSemantics

A semantics for CUDA Tile IR in Lean 4, translated from the
[Tile IR specification](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html),
for verifying the passes of the cuTile compiler. 🚧

Build with `lake build`. Currently, no Mathlib dependency (might change).

The [memory model](../MemoryModel) is developed separately from this project and will become a dependency.

| Tile IR                                                                       | Lean                                                   |
| ----------------------------------------------------------------------------- | ------------------------------------------------------ |
| `tile<i32>`, `constant`, `addi`, in two's complement                          | [`Integers.lean`](FormalSemantics/Integers.lean)       |
| `cmpi`, `mini`, `maxi`, `select`, `xori` on `i1`                              | [`Comparisons.lean`](FormalSemantics/Comparisons.lean) |
| Rank-1 and rank-2 tiles as functions; elementwise `addi`, `permute`, `reduce` | [`Tiles.lean`](FormalSemantics/Tiles.lean)             |
| Tiles of any shape; SSA statements and regions; `eval` for straight-line code | [`SSA.lean`](FormalSemantics/SSA.lean) 🚧               |
| Translation validation on cuTile passes                                       | 🚧                                                      |

## Target Theorem

Inspired from CompCertTSO (although extremely different setup)

```lean
def validated (p : Program) : Option Program :=
  let q := compilerPass p
  if refines q (opt p) then some q else none

theorem validated_correct : ∀ (p q : Program) (args : Args),
    validated p = some q →
      behaviours TileIRMemoryModel q args ⊆ behaviours TileIRMemoryModel p args
```

For every program `p` and all arguments `args`: if `validated p` is defined, every behaviour
of its result is a behaviour of `p`. A program that can have undefined behaviour on `args`
has every behaviour. `behaviours M p args` is the set of outcomes `p` can have on `args` under the memory model `M`.

`compilerPass` is a real-world compiler pass. `opt` is the same pass, defined and proved correct in Lean. `refines` is syntactic equality modulo constraints (which might require serious work).

## Spec and Compiler Sources

- [CUDA Tile IR specification](https://docs.nvidia.com/cuda/tile-ir/13.5/)
- [cuTile Python](https://github.com/NVIDIA/cutile-python), the Python frontend for TileIR
- [cuda-tile](https://github.com/NVIDIA/cuda-tile), the Tile IR dialect and tools
