# 循环词轨道范数与三类循环总复形的同调

来源：《同调代数》第 27 章 [第 27.2 节](../../../books/homological-algebra/27_cyclic_norm_and_word_periodicity.md)，定理 27.2（单个正长度轨道的循环同调）（固定修订 4f25fe002178b966890f268fec35143b02227e3d，38–46 行）。原文第 27.1 节式 (27.2) 的范数、核像与轨道重复数计算也独立验证。与历史严格审阅结果 laplace-audit-s4-homological-ch25-36-20261227（结果树 073b282e641563457cc9cb02eb5a400fa84bf726）相同，章哈希 365e27bff069d9a5f2f98b8676e9bb0177b64f2da5e563daf2e0d42467f0c7e8。无稳定 h-* 锚，按已审校固定修订精确字节索引。

[Lean 源码](CyclicOrbitHomology.lean) · [局部来源索引](CyclicOrbitHomology_SOURCE_INDEX.jsonl)

## 已核验的数学结论

- 对任意非空实际字母列表 w，leastPeriod 取真正最小正回转长度；rotate_mod_leastPeriod、leastPeriod_dvd_iff_rotate、word_period_divides_length、distinct_period_rotations 和 actualOrbitEquiv 证明全部不同旋转恰可由 Fin L 枚举且 L 整除词长 m（不是将这些条件作为未经证实的输入）。wordRepetitions 从实际字词得到正整数 s=m/L。wordVectorEquiv、wordVectorEquiv_rotation 将实际轨道系数向量及原词的旋转拉回识别为有限坐标旋转；正向编号在实际基上对应反向旋转，与教材 b=1−ρ 约定一致，方向不影响范数。actualWordNorm 是实际 m 个起点的旋转和；actualWordNorm_multiplicity 由逐位置求和证明其每一坐标都是 s·ε(v)，即 B'=s ε σ。
- 在有限自由向量空间 E=k^L 上，ε 为系数求和，σ 为常数向量线，σ 单射、ε 满射。boundary_kernel 和 boundary_image 证明 ker(1−ρ)=im σ、im(1−ρ)=ker ε，后者通过显式前缀和构造每一个和零向量的原像。rotationNorm_multiple 用 Fin(s·L) 的实际直积索引逐项重排证明完整范数，不以 s、L 在 k 中非零为前提。互补箭头二次复合为零；s 在 k 中非零时 norm_kernel、norm_image 给两处真正合，s=0 时第二箭头确为零。kernelBoundaryEquiv 与 cokernelBoundaryEquiv 构造实际核/余核的一维同构；不把求和为零误认为常数向量为零。支持任意特征。
- periodic 是真实 Mathlib ℤ 指标余链复形（余链度 t 对应教材物理同调度 −t），每个总度恰一个 u 层，奇物理度出射 b、偶度出射 uB'。negative 与 ordinary 是该实际复形沿 embeddingUpIntGE(-1)、embeddingDownNat 的 brutal truncation，分别保留物理度 n≤1、n≥0。periodic_isZero、periodicEquiv、periodic_isZero_iff 给全部整数度的消失/一维同构及确切判据。negativeTopCycleEquiv 计算真实负循环端点同调为 ker b，ordinaryBottomCokernelEquiv 计算实际普通循环端点同调为 coker b；负循环所有更低度及普通循环所有更高度均通过现有 restriction/extend 同调同构识别到周期内点，范围外链项和同调为零，negativeBelow/ordinaryAbove 的两种情形及 Outside 声明直接量化所有相应整数。
- 空词另建真实零微分周期复形：仅偶物理次数为 k，奇度为零；emptyPeriodicHomologyIso、emptyNegativeWithin/Outside、emptyOrdinaryWithin/Outside 证明这三种实际截断复形上所有度的空词贡献。wordPeriodic_isZero_iff_char 对实际非空词的重复数核验正特征周期模型的恰当消失条件，wordPeriodic_isZero_charZero 给特征零全部非空词周期模型消失。

## 覆盖边界

本次已完整核验原文定理 27.2 在两项轨道混合模型及其三类总复形中的全部结论，且证明真实循环单词轨道与所用有限坐标的对应。**仍未独立形式化完整正规化 Hochschild 混合 bar 复形与该小混合模型的全局 b/B 拟同构，以及无限负/周期化的比较**（教材 27.1、25.1）；因此整个源定理保守记录为 partial，而非把局部模型结果冒充整个原始正规化循环同调的比较。没有声称原文全部其它结论或练习已形式化，也未改动已有 HH0/HH1/HH≥2 模块或共享入口。只使用 Mathlib 标准允许公理。
