# 临界多祖先森林总规模与移动代数 PGF

本模块记录三个明确的数学对象，独立核验。原始理论为均值 1、正有限方差的临界单型 Galton–Watson 标签过程，方差的一半为 (a>0)。外尺度 (n) 下根数 (k_n/n	o xge0)，代数 (m_n/n	o t>0)，根空间独立同分布。无预设目标递推、有限零质量极限或联合极限。

| 原文对象 | 核验状态 | Lean 结论 |
|---|---|---|
| 定理 6.1 | 部分 | `critical_forest_total_weak_limit`：原始独立根空间实际尺度化总规模测度弱收敛至真实复合 Poisson 指数随机和。没有证明幸存根数的 Poisson 弱收敛及两者联合弱收敛。 |
| 推论 6.2 | 完整 | `critical_forest_limit_laplace`、`critical_forest_limit_zero_mass`、`critical_original_forest_zero_limit`，同时证明确实存在该总规模弱极限。零点质量的离散极限由真正的有限乘积事件得到。 |
| 式 (6.4) | 完整 | `moving_generation_log_pgf_limit`、`moving_generation_variable_log_pgf_limit` 固定或移动拉普拉斯参数收敛至 (lambda/(1+atlambda))。包括 (lambda=0)。 |

实际根数、实际代规模、实际有限产品、实际条件概率与原始独立标签空间一致；见 `external_scale_forest_law_eq_label_product`。该证明复用已有单根 Yaglom 和存活渐近、Mathlib 的实对数极限及 Portmanteau 定理。它还证明紧变换的**拓扑**嵌入性质：原状态空间中的闭集恰为紧空间闭包的原像，故紧空间的矩收敛真的推出原来的非负实数状态空间中的弱收敛。并非假设拉普拉斯连续性定理或只证明紧变换概率收敛。已证明未归一化整数总人数零事件与正外尺度时的尺度化总人数零事件等值。对零点质量，从实际 Mathlib 指数律和有限产品求和推导 Poisson 混合中的空和零点质量，不用弱收敛错误推断原子概率。移动代生成函数的固定与移动非负参数均在原始实际 PGF 上证明。

标准 Mathlib 已有部分组件（Poisson PMF、binomial theorem、指数测度、自然数 log(1+g) 渐近、有限独立产品积分、Portmanteau）；未找到上述具体临界森林实际总规模极限及移动代 PGF 定理。使用现有组件而非重复证明。

版本边界：源索引固定可重放提交 `60824fdc9169614e9c27d38686b90b4f7387a47f`。独立审查树 `083c09d9b60ecfa0da121702cf13f266519eb53b` 与当前章节全文精确相同；固定提交的全文只在无关例题6.3第31行与其不同，前置第7行、三个对象的精确行区间与三版本完全一致。源索引记录精确哈希与已真实内核验证的公开声明；本工作未修改教材、旧模块、或共享入口。Math Workspace 没有为此固定章节对象给出可用 anchor ID，故以真实 Git 固定源及 book manifest locator 定位，不伪造 anchor。

不把定理 6.1 的边际结果冒充完整联合极限；本次未证明例题6.3、两时刻联合分布或习题。
