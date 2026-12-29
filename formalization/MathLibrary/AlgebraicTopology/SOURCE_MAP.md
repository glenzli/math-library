# 代数拓扑来源对照

## 第一章练习 1.2

本批采用教材修订 `83557766cc91383beb8d514e1de88083b5494b33`，对应第一章练习 1.2 与解答 1.2。原题和配答各自的行区间、整文件及区间 SHA-256 记录于本册索引。 [第一章](../../../books/algebraic-topology/01_homotopy_and_deformation_retracts.md#练习) [配对题解](../../../books/algebraic-topology/SOLUTIONS.md#第一章) [来源索引](SOURCE_INDEX.jsonl) [稳定锚稿](../../source-anchors/book-algebraic-topology/01-interval-endpoints.md)

`endpoint_inclusion` 是实数子空间 $\{0,1\}$ 到 $[0,1]$ 的包含。`not_exists_continuous_endpoint_retraction` 排除以此包含为右逆的连续映射。证明按题解复合到 $\mathbb{R}$ 的包含，取实值映射的两个端点，经中间值定理取得 $1/2$，再以原映射的值域推出矛盾。

从仓库根目录运行以下命令可单独复核本批。Lean 版本为 4.29.1，Mathlib 固定于 `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。首次检出可先通过官方缓存端点获取本模块的两个导入及其传递依赖。

```sh
cd formalization
env -u MATHLIB_CACHE_USE_CLOUDFLARE MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 \
  lake exe cache get Mathlib.Topology.MetricSpace.Pseudo.Lemmas Mathlib.Topology.Order.IntermediateValue
lake --no-cache build +MathLibrary.AlgebraicTopology.IntervalEndpoints:olean
python3 verify_sources.py --index MathLibrary/AlgebraicTopology/SOURCE_INDEX.jsonl
```

## 第一章练习 1.1

同一教材修订中的练习 1.1 与解答 1.1 对应 `AnnulusDeformation`。圆环是欧氏平面 `EuclideanSpace ℝ (Fin 2)` 中范数介于 1 和 2 的子空间。外圆是以零为中心、半径为 2 的度量球面。 [原题](../../../books/algebraic-topology/01_homotopy_and_deformation_retracts.md#练习) [配对题解](../../../books/algebraic-topology/SOLUTIONS.md#第一章) [稳定锚稿](../../source-anchors/book-algebraic-topology/02-annulus-outer-circle.md)

`radial_scale` 与 `radial_motion` 实现解答中的径向公式。`radial_motion_norm` 证明运动点的范数是原半径与 2 的凸组合，`radial_motion_mem` 给出圆环的两条界。`retraction_apply` 给出末时刻的径向投影，`retraction_comp_inclusion` 核对回缩等式。`deformation` 将联合连续性、两端映射与全程固定外圆组合为 `HomotopyRel`，时间为积空间的第一坐标。

```sh
cd formalization
env -u MATHLIB_CACHE_USE_CLOUDFLARE MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 \
  lake exe cache get Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.Topology.Homotopy.Basic
lake --no-cache build +MathLibrary.AlgebraicTopology.AnnulusDeformation:olean
python3 verify_sources.py --index MathLibrary/AlgebraicTopology/SOURCE_INDEX.jsonl
```
