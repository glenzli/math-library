# 三维 Regge 演算

把欧氏四面体按三角面粘起来，每块内部都是平坦的。绕一条内边时，横截面的角和却可能不足一圈或超过一圈。本书先算这条边的实数亏角与平行移动，再证明四面体内二面角的带权微分恒等式，最后通过变分得到三维真空的 Regge 边方程。

读者需要欧氏向量、Gram 矩阵和多元微分。本书在有限的定向闭三维单纯剖分上工作，使用非退化欧氏四面体。若想先看曲面上的角缺失，可从《离散微分几何》第 3 章的三角网格和第 30 章的顶点回转读起。

## 正文

1. [绕着一条内边走，平行移动转了多少](01_edge_defects_and_normal_holonomy.md)。从法截面算边亏角，证明回转固定边方向，并用具体截面识别回转遗漏的整圈信息。
2. [四面体的二面角变化怎样彼此抵消](02_euclidean_schlafli_identity.md)。从 Gram 矩阵刻画允许的边长，再用面的三边闭合证明 Schläfli 恒等式。
3. [改变一条边长，怎样读出 Regge 方程](03_regge_action_and_edge_variations.md)。逐块消去角微分，比较单纯形边界的带约束驻值与平坦环面的真空驻值。

[习题解答](SOLUTIONS.md)

## 延伸阅读

- Regge 以分片平坦几何表达引力作用量的原始论文。Tullio Regge, *Il Nuovo Cimento* **19**, 558–571，1961。[General relativity without coordinates](https://doi.org/10.1007/BF02733251)
- 格点引力、Regge 演算及相关离散方法的主题编号为 83C27。[MSC2020，第 204 页](https://msc2020.org/MSC_2020.pdf#page=204)

书稿采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 许可。
