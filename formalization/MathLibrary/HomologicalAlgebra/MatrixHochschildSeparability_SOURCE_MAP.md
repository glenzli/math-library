# 全矩阵代数的分离元与 Hochschild 正次消失（练习22.3）

来源：《同调代数》第22章 [练习22.3](../../../books/homological-algebra/22_hochschild_bar_resolution_and_yoneda_cup.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，91–95行，`ch22-ex03`，区间 SHA256 `155b298a7a8cd1315c8e402b8c0293c1c1b6264bacf36e3063729fc9d1c0a292`，固定修订整章 SHA256 `060fb2cd7a833f4be30ee43056f0001edf85f6f90513bba8f8e3bd2365eacde4`。

配对 [练习22.3 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十二章)，737–748行，`ch22-ex03-answer`，区间 SHA256 `7d45fad3576bc4798a049c71958e958ebbaeb1151b1d99e90fdfdcc00dac8395`，固定修订整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。包络代数/双模/Ext 定义7–17行 SHA256 `a64ff0ab24ffc69aef15c34c39899b30b9a0c40e64daa62c4aac1b9032ae0f9b`。题答及该上下文在 HEAD、独立严格数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 和当前逐字一致，其他章内变化仅引文。

[Lean 源码](MatrixHochschildSeparability.lean) · [局部来源索引](MatrixHochschildSeparability_SOURCE_INDEX.jsonl)

- `A/E` 是实际全矩阵环、实际包络张量代数，`action_tmul` 核证实际左右乘法作用。对任意有限非空指标集和指定 t，`separability` 为实际矩阵单位求和，`mu_tmul/mu_e` 证真实乘法及 μ(e)=1。
- `e_central_unit` 分别用唯一非零矩阵单位项 i=v 与 i=u，严格保持反代数乘法顺序；`e_central` 经实际矩阵单位加法及标量组合推广。
- `sigma(a)=(a⊗1)e` 是真正 E-线性映射，`split` 证 μσ=id。 `projective` 直接复用 Mathlib 投射分裂定理。`positive_HH_vanish` 对任意系数 E-模和任意正次数的实际 Abelian.Ext 给零群。
- `center_scalar` 复用标准矩阵中心等于标量矩阵；`end_left/end_right/end_center` 核证实际 E-自同态按中心值确定，`scalarEnd` 给标量代表；`HH0Equiv` 复用真实 Ext^0/Hom 的加法同构并给 k 的加法同构。
- 完整题答；实际 Ext 意义的正次全部消失，不冒认一般 bar 或杯积比较。25 个实际内核声明仅标准公理。独立本地冻结，无提交推送。
