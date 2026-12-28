# 二维阿贝尔李代数 Koszul 闭链的真实收缩（练习28.2）

来源：《同调代数》第28章 [练习28.2](../../../books/homological-algebra/28_chevalley_eilenberg_resolution_and_pbw_filtration.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，69–73行，`ch28-ex02`，区间 SHA256 `58b0d26759814742cf434ed8a514ef5a180f0a52d912b314d564b6002d240dac`，整章 SHA256 `a31fe6de3e25b2ab5694a220a239132f344e39a2ba6d7b9ee164254882429b86`。

配对 [练习28.2 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十八章)，985–989行，`ch28-ex02-answer`，区间 SHA256 `4320b76a0a95538402faa884b401ad04825e909236f4ab458996fe0154eac63a`，整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。正文42–55行（定理28.3的 h/m 公式）区间 SHA256 `f195af3fe092912e3225a106a625130afeda8bbd64c320398793d991263fe28d`。以上精确区间在固定 HEAD、严格独立数学审校冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726` 及当前逐字一致。

[Lean 源码](AbelianKoszulHomotopy.lean) · [局部来源索引](AbelianKoszulHomotopy_SOURCE_INDEX.jsonl)

- `abelian_bracket` 核证真实二维李代数括号为零；`basis_decomp/basis_coords` 核证实际基；`P` 为真实二元多项式，`K1/K2` 为实际张量和外幂。`linPoly_e/f` 给基与变量真实对应。
- `d1/d2` 用真实张量泛性质、交替化及外幂泛性质构造真正线性微分；`d1_tmul/d2_tmul_wedge` 对任意输入验证教材公式，`d_square` 证明完整复合平方零，不仅对一个闭链。
- `h1` 为真偏导与首位楔积张量映射，`h1_tmul` 验证任意一次纯张量的实际运算，`h_Xf/h_Ye` 给题解两项。两个变量均实际齐次1，外积次数1，故总度2。 `cycle_closed` 给真闭链；`homotopyPreimage/preimage_formula/preimage_boundary` 在真张量和外幂空间计算 h/2 及实际边界。
- 完整题答，交换多项式 Koszul 情形，不声称一般 PBW、UEA/对称代数比较或一般 CE 自由分解。40个声明真实核验证，仅标准公理，无未证占位。只本地冻结，无提交推送。
