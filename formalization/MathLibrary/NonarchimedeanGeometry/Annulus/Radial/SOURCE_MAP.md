# 闭环域径向 Gauss 范数的 Lean 对应

该批对应修订 `c1fd945e8a87405a2c3e1ccc9fe1d59601e31b3d` 的命题 2.4。行段和原文哈希见[逐对象索引](SOURCE_INDEX.jsonl)。[来源对象](SOURCE_OBJECTS.md)记录隔离 Math Workspace 项目的稳定锚点和逐字命题。

`RadialNorm` 从轴上代表构造径向范数，并证明差值控制、坐标公式和两端的最大值公式。`LaurentInAnnulus` 识别通常的 Laurent 系数及稠密 Laurent 多项式子代数。`LaurentGauss` 通过乘单项式清去负幂，将乘法性归至 Mathlib 的普通多项式定理。`RadialPoint` 完成向商代数的连续延拓，构造相应 Berkovich 点，并推得商范数的幂乘法性。

隔离构建使用 Lean 4.29.1 及 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`，实际核验 1 个来源锚点和 115 条本批内核声明。命题 2.5 待继续形式化。公共入口由原维护者集成。
