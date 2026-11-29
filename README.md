# Outer 4-Quasi-Planar Drawings of Planar Graphs

**idyllic47 · November 29, 2026**  
[Preliminary paper (PDF)](paper/outer_four_quasiplanar.pdf) · [LaTeX source](paper/outer_four_quasiplanar.tex) · [Lean library](OuterFourQuasiPlanar.lean) · [Repository URL](https://github.com/idyllic47/outer-four-quasiplanar-lean4)

A graph admits an **outer $k$-quasi-planar** circular drawing if its vertices can be arranged on a circle so that no $k$ straight-line chords mutually cross in their interiors. Every $3$-page book embedding is outer $4$-quasi-planar, and Yannakakis's $4$-page theorem yields outer $5$-quasi-planarity for all planar graphs. Question 18 of Chaplick et al. asks whether every planar graph is outer $4$-quasi-planar.

This standalone Lean 4.36.0 package formalizes pure structural theorems on Question 18 without mechanical graph enumeration: arbitrary-depth Bekos recursive satellite hierarchies, explicit $3$-page book embeddings for all planar $3$-trees, a complete $8$-vertex obstruction characterization ($K_8$), a structural $K_5$-free $9$-vertex proof raising any planar counterexample lower bound to $10$ vertices, $K_8$ separation from $4$-page embeddability, and the exact $12$-vertex threshold for order-preserving edge splicing.

### Lean-verified results

| Result | Module | Main declarations |
|---|---|---|
| Bipolar interval criterion and arbitrary-depth Bekos hierarchies | [RecursiveSatellites](OuterFourQuasiPlanar/RecursiveSatellites.lean) | `all_interval_children_iff`, `bekos_hierarchy_outer4`, `recursive_satellites_outer4` |
| Explicit $3$-page book embeddings for all planar $3$-trees | [PlanarThreeTrees](OuterFourQuasiPlanar/PlanarThreeTrees.lean) | `planar_three_tree_book`, `planar_three_tree_outer4`, `outer4_of_at_most_three_pages` |
| Exact $8$-vertex obstruction ($K_8$ only) | [EightVertices](OuterFourQuasiPlanar/EightVertices.lean) | `eight_fails_iff_complete` |
| $K_5$-free $9$-vertex theorem and $K_8$ $4$-page separation | [NineVertices](OuterFourQuasiPlanar/NineVertices.lean) | `nine_vertices`, `four_pages_alone_insufficient` |
| Sector rings and single-level satellite rings | [SatelliteRing](OuterFourQuasiPlanar/SatelliteRing.lean), [Core](OuterFourQuasiPlanar/Core.lean) | `satellite_ring_outer4`, `bekos_ring_outer4`, `bekos_275_outer4`, `sector_composition` |
| Exact $12$-vertex threshold for order-preserving edge splicing | [Core](OuterFourQuasiPlanar/Core.lean), [StackedSplice](OuterFourQuasiPlanar/StackedSplice.lean) | `add_short_rows`, `small_splice_extends`, `lock_every_gap_fails`, `stacked_face_every_gap_fails` |

### Reproduction

Run the following commands in PowerShell from the repository root (`leanprover/lean4:v4.36.0`, bundled `Std` only):

```powershell
$env:PATH = "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.36.0\bin;$env:USERPROFILE\.elan\bin;$env:PATH"
lake build
if ($LASTEXITCODE) { throw 'Build failed' }
foreach ($m in 'OuterFourQuasiPlanar.GraphBase','OuterFourQuasiPlanar.Core','OuterFourQuasiPlanar.SatelliteRing','OuterFourQuasiPlanar.RecursiveSatellites','OuterFourQuasiPlanar.PlanarThreeTrees','OuterFourQuasiPlanar.EightVertices','OuterFourQuasiPlanar.NineVertices','OuterFourQuasiPlanar.StackedSplice','OuterFourQuasiPlanar') {
    lake env leanchecker --fresh $m
    if ($LASTEXITCODE) { throw "Kernel check failed for $m" }
}
rg -n '\b(sorry|admit|axiom|unsafe|partial|native_decide|ofReduceBool)\b' OuterFourQuasiPlanar OuterFourQuasiPlanar.lean
if ($LASTEXITCODE -ne 1) { throw 'Expected zero matches' }
foreach ($pass in 1,2) {
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=paper paper/outer_four_quasiplanar.tex
    if ($LASTEXITCODE) { throw "Paper build failed on pass $pass" }
}
```

All builds and kernel checks pass using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Manuscript preparation and packaging were AI-assisted. Released under the [MIT License](LICENSE).

## 中文说明

若一个图的顶点可以排在圆周上，使任意 $k$ 条直线弦均不在内部两两互交，则称该图可作外 $k$-拟平面画法。Question 18 询问是否所有平面图都可作外 $4$-拟平面画法。本仓库仅收录不依赖机械枚举的 Lean 4.36.0 结构化证明：

- **任意深度 Bekos 卫星树族**：建立双极私人区间的充要粘接判据，并证明共享两极的 $Q_{10}$ 条带及任意深度递归卫星族均避开四边互交。
- **全部平面 3 树的三页书嵌入**：形式化 Heath 的递归三页构造，证明所有平面 3 树及一切至多三页书嵌入的图均避开四边互交。
- **九点无 $K_5$ 定理与 $K_8$ 分离**：证明 8 点简单图中只有 $K_8$ 无法避四交，所有 9 点无 $K_5$ 图均避四交，将平面反例顶点数下界推进至至少 10；同时验证 $K_8$ 可四页嵌入但非外 4-拟平面。
- **保序加边插入的 12 点门槛**：证明沿旧边插入新邻点且保留旧序时，$\le 11$ 点总可行、$12$ 点（含平面 3 树）出现全空位障碍。
