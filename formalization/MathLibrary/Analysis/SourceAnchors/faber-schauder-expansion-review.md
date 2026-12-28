# 三角帽展开与平方函数误差

实际二进插值的三角帽展开一致收敛，端点与中点系数唯一，误差由最大系数的可和尾控制。 核对三角帽的支集和节点，证明真实插值是分格仿射。在任意连续 f 下验证实际有限和的一致极限，对绝对可和层给出实际级数。系数恢复、每层最大值及非空可和尾分别有证明。

平方函数的中点缺口为 −4⁻ʲ/4，最大插值误差为 4⁻ⁿ/4，系数尾界为 4⁻ⁿ/3。 逐格证明割线误差的实际乘积公式，最大值在中点取得。用几何级数核对尾界和准确误差的 4/3 比例。

[稳定来源页](40-faber-schauder-expansion.md) · [逐对象索引](faber-schauder-expansion-source-index.jsonl) · [契约](faber-schauder-expansion-contracts.json)

```sh
lake build MathLibrary.Analysis.FaberSchauder.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/faber-schauder-expansion-source-index.jsonl
```
