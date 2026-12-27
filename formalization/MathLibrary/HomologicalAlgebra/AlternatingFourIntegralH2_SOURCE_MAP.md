# 交错群 A₄ 的整系数二阶上同调及 Sylow 检测

来源：《同调代数》第 17 章 [练习 17.5](../../../books/homological-algebra/17_cohomology_transfer_and_double_cosets.md) 和 [完整题解](../../../books/homological-algebra/SOLUTIONS.md#第十七章)，固定修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976，题目第 96–100 行（ID ch17-ex05），题解 557–563 行（ID ch17-ex05-answer，for ch17-ex05）。
- 章 SHA256 6ab9ff5dd87015618303e32ea1418d1fe81b560540e677e75e8bd87da08fae33；题目区间 09654194f5256f738bfefa91db37e4003d4c14a47bbb5b50dd0cdf182b5a5e02。
- 固定版本题解文件 SHA256 36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9；独立题解区间 767e141517ee3dbb3652cd8505e20d54e08f4fd19edbca5962de76f18dc1c97c。
- 两个完整题目/题解块与历史严格审校 laplace-audit-s4-homological-ch13-24-20261227（结果树 a8eb2c963e9919fe82d1f8d7f753b37198a88932）及当前相应块逐字一致。其他题解的并行变更未读取或修改。

[Lean 源码](AlternatingFourIntegralH2.lean) · [局部来源索引](AlternatingFourIntegralH2_SOURCE_INDEX.jsonl)

## 练习 17.5 与题解，完整证明

- 复用 Mathlib 的真正交错群 A₄ 与正规 Klein 四元子群 V、阶数 12 和 4 及唯一 Sylow 2 性质；不使用已有 A₄ 阿贝尔化结论或把 V 等同于交换子群的库定理。
- `character_index_annihilates` 从真实字符核商阶数整除子群指数，推出限制为零的真实字符被该指数杀死；`integralH2_sylow_detects` 结合前一已核验 [IntegralH2Characters](IntegralH2Characters.lean) 的真实自然同构，在实际 Mathlib 非齐次群上同调拉回上证明 Sylow p 主检测，直接实现所需限制映射的语义，无模型比较缺口。
- 三个实际双换位 v1,v2,v3 和实际三循环 t 均以具体排列定义。逐点验证 t 共轭轮换、v1*v2=v3、平方为单位及三个双换位与单位穷尽真实 V。任意字符共轭不变，故在三个非单位元上同值 d；乘积等式迫使 d+d=d，从而真实字符在 V 限制为零，`restriction_V_zero` 通过自然性得真实 H² 限制零态射。
- `integralH2A4_annihilated` 复用前一 [FiniteGroupCohomologyDetection](FiniteGroupCohomologyDetection.lean) 真上同调整数湮没，给 12 杀死全部真实 H²；`integralH2A4_primary_decomposition` 明确 4−3=1 的 Bézout 分解。利用真正 Sylow2 检测与 V 限制零，证明 2 主为零、所有类是 3 主。
- 对任意实际三循环 σ，C 为它的真正整数幂子群，阶3且为 Sylow3；`C_meets_V_trivially` 用 2、3 互素证明 C∩V={1}。商 A₄/V 实际阶3；`quotientC_equiv` 的实际映射正是商投影在 C 的限制，为群同构。
- `integralH2A4_restrictionC_injective` 用真正 Sylow3 检测使 C 限制在全部 H² 上单射；`inflationV_restrictionC_isIso` 证明实际商膨胀和 C 限制的复合是实际群同构所诱导的拉回（使用实际 functoriality 与自然性），故同构；真实 C 限制满射。`inflationV_has_nonzero_three_primary` 给出真正非零的 3 主膨胀类，来源为真实商 H²。
- 对任意实际阶3群，利用 Mathlib 循环群等价与真实 ℚ/ℤ 的 3-湮没元素精确为 0、1/3、2/3 的证明，用 ZMod.lift 构造真正的字符群同构与 H² 同构。 `integralH2A4_restrictionIso` 以前一真正限制为正向箭头，`integralH2A4` 复合 C 上实际 H² ≅ ℤ/3；`integralH2A4_explicit` 使用已证实际三循环 t，给出无额外条件的实际同构。

一项完整练习和配对题解，75 个声明通过真正 pinned Lean 内核。只依赖允许的标准公理；不重复计上一 (17.4) 或 S₃ 实例。未改共享入口、教材或题解、任何旧模块。
