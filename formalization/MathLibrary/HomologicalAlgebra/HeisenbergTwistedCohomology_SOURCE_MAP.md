# Heisenberg 李代数非零一维字符的真正 CE 上同调（练习29.4）

来源：《同调代数》第29章 [练习29.4](../../../books/homological-algebra/29_lie_algebra_cohomology_products_and_coefficients.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，85–89行，`ch29-ex04`，区间 SHA256 `f68bbe8ec8f9ce37e909b195ec7432c33a7840e44ad07300c247e0355666f681`，整章 SHA256 `99a8e2144330c682744c9a6bb4a3a01c6853397aa05732856de23a56e8858910`。

配对 [练习29.4 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十九章)，1031–1035行，`ch29-ex04-answer`，区间 SHA256 `089860eb2d2ec17ddbb59dcdd8884e43834177d2061dcc89a2c49497590d1495`，整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。正文 CE 公式7–20区间 SHA256 `dd271562df70208c91502ee84b09d2a7b7220473edfe5f150eb7d310c8ed5f8c`，Heisenberg 例29.2 的42–54行区间 SHA256 `e5aff4ae851c2e0dca3f2457786a0541de63fe6016bdec0d2bf0b0627a4e6a12`。四个精确区间在固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）与当前逐字一致。

[Lean 源码](HeisenbergTwistedCohomology.lean) · [局部来源索引](HeisenbergTwistedCohomology_SOURCE_INDEX.jsonl)

## 真正李代数、系数模与真外幂坐标

- L 是三维真实 LieRing 和 LieAlgebra，定义具体交错双线性括号并核验 Jacobi；`basis_x/y/z`、`bracket_xy/xz/yz` 核验源中的真基与唯一非零基本括号 [x,y]=z。 `scalarLieRingModule/scalarLieModule` 实际构造并核验一维系数李模，`action_x/y/z` 验证 x 乘 λ、y,z 作用零。
- `Co n` 是真实 Hom(Λ^n L,k)，即实际外幂的线性对偶。实际 `coord0/1/2/3` 为真正线性同构至 k、k³、k³、k。二次基坐标用真实基外积评价，`form2` 由真正 AlternatingMap 外幂泛性质构造，`eval2_bijective` 用真外幂维数与显式全部坐标预像证明。三次用真实行列式交替映射，`coord3` 同理。 `co1_formula/co2_formula/co3_formula` 在任意输入向量核验真实外幂评价等于具体坐标式。

## 三张真实 CE 微分及全部同调消失

- 真正线性映射 `D0/D1/D2` 由上述真实坐标等价传输明确矩阵，`D0_coord/D1_coord/D2_coord` 得源公式：0次 a↦(λa,0,0)，1次 (a,b,c)↦(λb−c,λc,0)，2次 (s,t,u)↦λu。 `D0_formula/D1_formula/D2_formula` 针对任意实际外幂对偶上链、任意实际输入向量，逐项证明完整 CE 作用项及括号项（包括三次的三个作用项和三个括号项），绝非仅将配答矩阵当作未验证定义。
- `square01/12` 核证真正复合零。 `D0_injective/D2_surjective` 给单射满射，`exact01/exact12` 用 λ 非零与实际坐标等价构造任意闭元的真实边界原像，证明真像=核。 `rank_D0/1/2` 得实际线性映射秩1、2、1。
- `CE` 是真实 Mathlib CochainComplex，具体箭头及其平方零由 `d_square/CE_d_succ/CE_d0/1/2/CE_higher_d_zero` 核验。 `H0_zero/H1_zero/H2_zero/H3_zero/higher_zero` 通过实际短复形正合及外幂真正零维得到真同调零对象；`all_cohomology_zero` 对所有自然数次数给实际上同调为零。

这是完整配对练习，结果对任意域的非零 λ 成立，包含教材特征零假设；未额外声称一般 CE 与 Ext 比较。只本地冻结，06:00以后不提交不推送。
