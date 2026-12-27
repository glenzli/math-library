# 截断块的真实 Yoneda 乘法（定理21.2 部分）

来源：《同调代数》第21章 [定理21.2](../../../books/homological-algebra/21_yoneda_products_for_truncated_polynomial_modules.md)，固定修订 `488e2af52aa0e342141faec5b8a74840a212cb25`，20–43行，SHA256 `0c02ad8383bf229ec47a34faa66dc88ffa8b8a256fa183c522ede8bb02baee69`，整章 SHA256 `a8007e5cc10831173e3ffd4d36d166d926c4960a819780d289e29e70b74e5565`。完整源区间与历史严格审校 `laplace-audit-s4-homological-ch13-24-20261227` 树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 及当前内容逐字一致。

[Lean 源码](TruncatedYonedaProducts.lean) · [局部来源索引](TruncatedYonedaProducts_SOURCE_INDEX.jsonl)

## 实质已证明部分

- 以 $a+b=m$ 重新索引互补块（原文 $b=m-a$），`source_parameters` 核证 $s=a-b$、$t=b-a$、$\ell=\min(a,b)$ 等于原参数。 `powerMap` 真正下降到多项式商模块，`powerMap_gen` 逐生成元求值，`powHom_comp` 证明实际映射复合幂次相加。
- 复用 [TruncatedPolynomialPeriodic](TruncatedPolynomialPeriodic.lean)（SHA256 717a1ff8ef3e1904839a4d4b460205db4275bf944b660f287dc1692973452569）与 [TruncatedStableHom](TruncatedStableHom.lean)（SHA256 aa945917ec6a52a5a7c81e31c1cddda411ef43b3f07ce20a95b9a23b30cad036）已有真实截断环、块、syzygy 短正合。 `S_exact` 是真正互补短正合列，`delta` 是实际 Mathlib 短正合的 extClass，`eta` 是真一次扩张经 $x^s$ 目标映射推出得到的 Ext 类，`zeta` 是互补真扩张的二次拼接，不是人为定义乘法的坐标。
- `comparison` 证明两互补短正合列之间真实比较图可交换（中间/左/右边幂次分别为 $s,t,s$），`delta_naturality` 直接调用真 extClass_naturality。 `eta_square`、`eta_square_smul` 在实际 Abelian.Ext 乘法下严格证明 $\eta^2=x^{s+t}\zeta$；`eta_zeta_comm` 证明真实交换。
- `samePower_smul` 识别真实零次乘幂类为标量作用，`scalar_precomp/postcomp` 证明标量中心作用于每个真 Ext 群。`samePower_zero`、`eta_annihilator`、`zeta_annihilator` 核证 $x^a=0,x^\ell\eta=x^\ell\zeta=0$；后一关系在 $b<a$ 时由真实经过自由正则模的因子分解和 extClass_comp 得证。
- `eta_ne_zero` 用真实 Ext 长正合序列与实际幂次映射生成元核证一次类非零；`shiftPositive` 从真实投射中间对象的高阶 Ext 消失推出实际维移线性同构，`delta_ne_zero`、`zeta_ne_zero` 及 `zetaShift_apply` 证明实际二次拼接非零、在每个正次数乘 ζ 为真实线性同构。所有结论无域特征限制。

## 未证明边界

未核证上述短正合扩张定义的类在特定周期分解的 extMk 坐标中逐类恰对应文中 P_d 循环值；虽然真实代表幂次映射与原文一致，这个比较仍是独立 obligation。未证明完整所有次幂基与无额外关系、最终分次多项式商同构、m=5,a=2 完整例。故此唯一已有定理标记 partial，不提前计完整，不计其它练习。38个声明通过实际 pinned Lean 编译及精确公理重放。
