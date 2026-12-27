# 单调逆函数的绝对连续性

本批逐项对应《数学分析》第 38 章固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的定理 38.2、命题 38.3、习题 38.1 和习题 38.4。 [逐对象索引](monotone-inverse-source-index.jsonl)

闭区间的真实反演由间值定理与紧域连续双射得到。单调函数的绝对连续性等价于导数积分恰好恢复总增量。一维换元公式与正导数点集的逆映对应把逆函数的导数积分化为前向正导数点集的长度，给出定理 38.2。命题 38.3 的内点用实际局部反演求倒数导数，补区用一维换元与单调函数的几乎处处可微性证明导数几乎处处为零。

立方根习题核对区间内的真实双向反演、实际积分表示和任意 Lipschitz 常数的失败。增量下界习题从一般单调函数的导数积分控制推得逆函数 Lipschitz 性，反向用实际可微内点的差商极限。

Lean 4.29.1 和固定 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，9 个模块通过严格编译，包含独立 Replay 入口。来源重放核对 4 个对象、2 对题答和 21 条公开声明的公理报告。Math Workspace 核验 4 项契约及 11 条锚定声明。 [稳定来源页](32-monotone-inverse-absolute-continuity.md) · [契约](monotone-inverse-contracts.json)

```sh
lake build MathLibrary.Analysis.MonotoneInverse.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/monotone-inverse-source-index.jsonl
```
