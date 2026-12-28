# Hasse 二阶系数给出导数杯平方的边界（练习23.3）

来源：《同调代数》第23章 [练习23.3](../../../books/homological-algebra/23_polynomial_hochschild_cohomology_via_koszul.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，75–79行，`ch23-ex03`，区间 SHA256 `d5877181e9b5c84eb95e3ea63dd19d15ffe31e72c32e999fd6c21d5d29238bae`，固定修订整章 SHA256 `022865a5d3e2bc40807cba79078dac472c5613b4f239811024c540b9a1dae887`。

配对 [练习23.3 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十三章)，794–802行，`ch23-ex03-answer`，区间 SHA256 `f879b13aa14ff742a085d5b27e5c161f6ca794a0d0cc2e030b2e26b8abb12eba`，固定修订整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。前章普通微分及杯积公式 [22.2、22.3](../../../books/homological-algebra/22_hochschild_bar_resolution_and_yoneda_cup.md)（39–48与55–60行顺次连接） SHA256 `e3952ed9e1c7eb69dea0fe3b79f3fafee20797828e510263ca2cdd231abbfa2e`。这些精确区间在 HEAD、独立严格数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 和当前均逐字一致；一般Koszul正合性/引用差异不涉及本题。

[Lean 源码](PolynomialHasseCupBoundary.lean) · [局部来源索引](PolynomialHasseCupBoundary_SOURCE_INDEX.jsonl)

- 复用 [HochschildBinaryInsertion](HochschildBinaryInsertion.lean) 的真实普通一至二、二至三次上链微分和平方零；WorkResult tree `c20fcd47583623d1b366af8b2f1d057ccb5cacc4`，Lean SHA256 `7f3e02a02bb581a391c9cc4717321553f982ce12d7764ac8792a98ab3cfe4ab1`，冻结及当前一致。
- `shifted` 是外层 t、系数 k[x] 的实际多项式 f(x+t)；`hasse_map_eval/shifted_coeff` 经单项式归纳及标准 Taylor 系数定理，证明其真实任意 n 次系数为 Hasse 导数。 `D_coeff/H_coeff` 给普通一阶导数、二阶 Hasse 导数。
- `H_product` 复用 Mathlib Hasse 乘法定理并展开二次求和；与题解相同的三项，全程没有除以2。
- `cup` 是实际双线性上链，`primitive=-H` 是实际线性上链，`primitive_boundary` 证真正 δ(-H)=D∪D；`cup_closed` 证闭合，而 `cup_on_X/cup_nonzero` 证明在 (X,X) 取1因而确实非零。 `primitive_charTwo/charTwo_boundary` 明确特征二时 -H=H，仍为边界。
- 完整题答，限此真实低次上链结论，不冒认一般Koszul/Ext比较或所有Hochschild杯代数。20 个声明通过真实 Lean 内核与标准公理核验，仅本地冻结，无提交推送。
