# 闭环域谱同胚的 Lean 对应

该批对应修订 `c1fd945e8a87405a2c3e1ccc9fe1d59601e31b3d` 的命题 2.5。行段和原文哈希见[逐对象索引](SOURCE_INDEX.jsonl)。[来源对象](SOURCE_OBJECTS.md)保留原命题及稳定锚点。

`DiscEmbedding` 将一元受限级数实现为闭双圆盘的第一轴子代数，并等距映入环域商。`LaurentSeminorm` 以清除负幂的公式定义 Laurent 多项式上的半范数。`SpectralExtension` 用不增距离的延拓给出环域谱点。`SpectralHomeomorphism` 证明互逆关系，并用 Laurent 近似的统一误差控制证明逆映射在点态拓扑下连续。

隔离构建使用 Lean 4.29.1 及 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`，实际核验 1 个来源锚点和 132 条本批内核声明。公共入口由原维护者集成。
