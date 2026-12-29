# 《数值分析》第 8 章练习 8.1 的一点高斯求积

[局部逐对象索引](SOURCE_INDEX.jsonl)记录教材修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的原题、配对题解及真实 Lean 证据。[稳定锚文稿](../../../../../source-anchors/book-numerical-analysis/08-gaussian-centroid.md)连接题面与两个误差计算。

`gaussianOne_centroid` 对实际一点高斯规则应用常数和一次精确性，得到权重为积分质量、唯一节点为带权重心。`weightedCentroid_interior` 用实际带权线性多项式的正积分给出两个严格不等式。

`gaussianOne_twice_x_quadratic` 对 $[0,1]$ 上的真实权 $w(t)=2t$ 核对前三个积分矩、$4/9$ 的求积值和 $1/18$ 的带符号误差。先把真实首一正交多项式识别为 $t-2/3$，再直接积分其平方，并使用首个失效单项式的精确余项定理核对。该余项是定理 8.9 在二次单项式上的多项式特例。
