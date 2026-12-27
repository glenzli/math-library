# 单调换元、复合与零集原像

本批对应《数学分析》第 39 章固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的定理 39.1、引理 39.2 与习题 39.1。 [逐对象索引](monotone-composition-source-index.jsonl)

通过一维 Jacobian 证明非负与可积实值权的区间换元。平坦段的导数权为零，退化区间的 Lebesgue 质量为零。在每个初始子区间，换元把复合增量写成同一个可积函数的积分，进而证明复合绝对连续，并几乎处处取得普通导数 (g'(f(x))f'(x))。

在非零导数处使用可数局部线性近似的行列式体积下界，使落在零测目标中的点组成零测集。平方根习题计算实际复合，在断点之外核对普通导数和链式乘积，平坦段的贡献为零。

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，6 个模块通过严格编译，包含 Replay 入口。来源重放核对 3 条记录、1 个题答对、10 条公开声明的公理报告。 [稳定来源页](34-monotone-substitution-and-composition.md) · [契约](monotone-composition-contracts.json)

```sh
lake build MathLibrary.Analysis.MonotoneComposition.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/monotone-composition-source-index.jsonl
```
