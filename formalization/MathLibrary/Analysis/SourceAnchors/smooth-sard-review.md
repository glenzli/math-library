# 光滑 Sard 定理

本批对应《数学分析》第 36 章固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的五个编号结论和五道配答习题。 [逐对象索引](smooth-sard-source-index.jsonl)

低维局部 Lipschitz 像的证明通过 Hausdorff 维数比较得到实际欧氏体积为零。正秩分支从非零 Fréchet 导数中选出真实枢轴，构造光滑坐标，把满射条件化为低维截面的满射条件。紧临界像的可测性保证可用 Fubini，再由可数局部图覆盖推广到整个正秩临界集。

严格平坦层使用实际迭代 Fréchet 导数抽取标量分量，证明该分量在整层为零。隐函数图把复合映射降到低维，并在相应参数点给出零导数。高阶平坦尾同时验证 Taylor 幂界、有限网格体积上界和全域零测。源维归纳合并各分支，涵盖零维定义域与任意正目标维。正则值稠密性由体积零测得到。

Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，24 个模块通过严格核验，包含独立 Replay 入口。88 个公开声明的公理报告和 10 条教材来源记录独立重放。Math Workspace 核对 10 项稳定契约及 31 条锚定声明，五组原题和配答均按固定基线核验。 [稳定来源页](30-smooth-sard-critical-values.md) · [契约](smooth-sard-contracts.json)

```sh
lake build MathLibrary.Analysis.SmoothSard.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/smooth-sard-source-index.jsonl
```
