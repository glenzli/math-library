# Fourier 衰减、周期 Gevrey 刻画与截断误差

本批对应《数学分析》第 33 章固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的七个编号结论和五道配答习题。 [逐对象索引](gevrey-fourier-source-index.jsonl)

连续 Fourier 变换使用教材的角频率，逆变换保留 (1/(2\pi)) 因子。全域 Gevrey 界经实际分部积分与阶数优化产生拉伸指数衰减。反向利用量化的全频域矩、Schwartz 测试和几乎处处反演得到光滑代表，且支撑保持紧。精确包形函数的较低阶排除也适用于比临界频域指数更快的统一衰减。

周期方向在 (2\pi) 周期上计算真实系数，覆盖零频。绝对重建和真正的逐阶导数级数给出尾项。余弦级数实例在零点的正尾给出首个遗漏频率的下界，其频率指数与周期 Gevrey 阶均有精确结论。

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，19 个模块通过严格编译，包括独立导入入口。来源重放结合 12 条来源记录、5 对配答和 49 个公开声明的公理报告。Math Workspace 核验 12 项契约与 18 条锚定声明。 [稳定契约](gevrey-fourier-contracts.json)

```sh
lake build MathLibrary.Analysis.GevreyFourier.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/gevrey-fourier-source-index.jsonl
```
