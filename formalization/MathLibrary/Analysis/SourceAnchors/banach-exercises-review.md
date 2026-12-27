# 层数公式练习的 Lean 对应

习题 29.1、29.2、29.4 和 29.5 及其配答来自固定教材修订 `3d168f1f9c5c91646fef8acdae71728fced63090`。 [原文区间、SHA-256 与逐对象对应](banach-exercises-source-index.jsonl)

- 抛物线两带的层数给出总变差 5。带权层数积分与参数积分均为 17/2。
- 一周正弦的零层数是 3，两个严格半带各为 2。层数积分与独立导数积分均为 4。
- 帐篷曲线左右两遍各贡献 Borel 高度带的测度。零测带的加权量与普通占用时间均为零。
- 两圈圆周对任意方向几乎处处有 4 个严格内高原像。截线长度为 $4\pi$，同一像的一圈周长为 $2\pi$。

合并有限穿越式 (29.1)、定理 29.1、推论 29.2、推论 29.3 和习题 29.3，本章共有九个已核对的对象。

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，四个模块的 Lake 构建、严格编译和独立导入均通过。正常来源验证入口重放了四对题答和 47 个声明的公理报告。 [四项稳定契约](banach-exercises-contracts.json)

```sh
lake build MathLibrary.Analysis.Banach.Examples.ParabolicCrossingCounts MathLibrary.Analysis.Banach.Examples.SineCycleCrossingCounts MathLibrary.Analysis.Banach.Examples.TentCurveWeightedIntegral MathLibrary.Analysis.Banach.Examples.TwiceAroundCircle
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/banach-exercises-source-index.jsonl
```
