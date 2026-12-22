# MemoryModel

An axiomatic memory model for CUDA Tile IR in Lean 4, translated from the
[Tile IR specification](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/memory_model.html). 🚧

Build with `lake build`.

To capture the weak memory model of CUDA Tile, we need the formal infrastructure from the Herding Cats paper (see below).

| Math                 | Lean       |
| -------------------- | -----------|
| Relations as Props   | [`PRel.lean`](MemoryModel/PRel.lean) |
| Decidable Relations  | [`Relations.lean`](MemoryModel/Relations.lean) |
| Executions           | [`Executions.lean`](MemoryModel/Executions.lean)         |
| Candidate Executions | 🚧         |


## Important Papers

- [Herding Cats - Modelling, simulation, testing, and data-mining for weak memory - Alglave et al](https://arxiv.org/pdf/1308.6810) - The seminal paper on formal treatment of weak memory models
- [Syntax and semantics of the weak consistency model specification language cat - Alglave et al](https://arxiv.org/pdf/1608.07531) - The specification language that I am modeling
- [GPU concurrency: Weak Behaviours and Programming Assumptions - Alglave et al](https://johnwickerson.github.io/papers/gpuconcurrency.pdf)
- [A Promising Semantics for Relaxed-Memory Concurrency - Kang et al](https://people.mpi-sws.org/~dreyer/papers/promising/paper.pdf) - Operational model for C++ 11's relaxed and release/acquire accesses; no SC accesses
- [Bridging the Gap between Programming Languages and Hardware Weak Memory Models](https://arxiv.org/pdf/1807.07892) - An intermediate model and Rocq (Coq) proof framework for proving compilation-correctness proofs for weak memory models
- [Burrow: A Proof Framework for Weak Memory](https://link.springer.com/chapter/10.1007/978-3-032-32526-6_10) - Proof framework in Agda for mechanising weak memory models
- [A Formal Analysis of the NVIDIA PTX Memory Consistency Model - Lustig et al](https://d1qx31qr3h6wln.cloudfront.net/publications/ASPLOS_2019_PTXMemoryModel.pdf)
- [Beyond the Fence: Sound Compilation for GPU and Heterogeneous CPU+GPU Systems - Sprokholt et al](https://users.cs.utah.edu/~vijay/papers/asplos27a.pdf)
- [CompCertTSO: A Verified Compiler for Relaxed-Memory Concurrency - Sevcik et al](https://www.cl.cam.ac.uk/~pes20/CompCertTSO/doc/paper-long.pdf) - The model compiler that I am using
- [Sequential Reasoning for Optimizing Compilers under Weak Memory Concurrency - Cho et al](https://www.cs.tau.ac.il/~orilahav/papers/pldi22.pdf)