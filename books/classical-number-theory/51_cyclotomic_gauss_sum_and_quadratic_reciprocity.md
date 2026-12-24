# 第五十一章　圆分域中的 Gauss 和：为什么两个奇素数的二次剩余性能够互反

前面的有限域 Gauss 和展示了二次字符与加法单位根相结合会产生平方根大小的振幅。若将同一个和视作圆分域里的代数整数，还会看见一个更强的算术性质：圆分自同构作用只改变其正负号，而模另一个素数进行 Frobenius 幂运算恰好实现同一个符号变化。本章将从圆分多项式的不可约性出发，建立所需的整数模型，计算二次 Gauss 和的平方，再在不扩张或混淆模数的前提下完成同余消去。最后得到两个不同奇素数之间的 Legendre 符号互反律，并补上负一、二这两个常用的补充公式。

## 51.1 素数圆分域与二次字符

设 $p$ 为奇素数，$\zeta=\exp(2\pi i/p)$，$K=\mathbb Q(\zeta)$。$p$ 次原根满足多项式
$$
 \Phi_p(T)=1+T+\cdots+T^{p-1}.
$$
该多项式在 $\mathbb Q[T]$ 中不可约：因为
$$
 \Phi_p(T+1)=\frac{(T+1)^p-1}{T}
 =\sum_{j=1}^p\binom pj T^{j-1},
$$
其首项系数为一，其余系数都可被 $p$ 整除，常数项为 $p$ 却不可被 $p^2$ 整除，故由 Eisenstein 判据不可约。平移变量不改变不可约性。于是 $K/\mathbb Q$ 的次数为 $p-1$。$\zeta$ 的共轭根恰为 $\zeta^a$（$a=1,\ldots,p-1$），都在 $K$ 中，故扩张是 Galois 的，自同构为
$$
 \sigma_a(\zeta)=\zeta^a,\qquad
 \operatorname{Gal}(K/\mathbb Q)\simeq(\mathbb Z/p\mathbb Z)^\times.
$$

定义二次字符 $\chi_p(a)=\left(\frac ap\right)$：整数 $a$ 若被 $p$ 整除，取零；否则若其余数是非零平方，取一；不是平方则取负一。因为 $\mathbb F_p^\times$ 循环群阶为 $p-1$，平方子群指数二，该字符为乘法字符，而且满足 Euler 判别
$$
 a^{(p-1)/2}\equiv\chi_p(a)\pmod p
 \qquad(p\nmid a).
 \tag{51.1}
$$
可选一个生成元 $g$ 把 $a=g^j$，则当且仅当 $j$ 偶时 $a$ 是平方，且 $g^{(p-1)/2}=-1$，立即得到公式。特别地，
$$
 \chi_p(-1)=(-1)^{(p-1)/2}.
$$
全部二次字符值在 $\mathbb F_p$ 上相加为零，因为非零平方与非平方数目相等。

## 51.2 Gauss 和的平方和 Galois 符号

定义
$$
 \tau_p=\sum_{a=0}^{p-1}\chi_p(a)\zeta^a\in\mathbb Z[\zeta].
$$
更早的[有限域 Gauss 和章节](37_finite_field_gauss_sums_and_quadratic_completion.md)已经分析过其模长；这里把全部所需的平方与自同构性质在圆分域中重新推导。

对 $b\in\mathbb F_p^\times$，利用换元 $c=ba$，
$$
 \sigma_b(\tau_p)=\sum_a\chi_p(a)\zeta^{ba}
 =\chi_p(b)\sum_c\chi_p(c)\zeta^c
 =\chi_p(b)\tau_p.
 \tag{51.2}
$$
其中 $\chi_p(b^{-1})=\chi_p(b)$。特别复共轭就是 $\sigma_{-1}$，故 $\overline{\tau_p}=\chi_p(-1)\tau_p$。

**引理。** $|\tau_p|^2=p$，且
$$
 \boxed{\tau_p^2=(-1)^{(p-1)/2}p.}
 \tag{51.3}
$$

**证明。** 排除零项后，将乘积中的两个非零指标写成 $a=tb$、$b\ne0$，其中 $t\ne0$。于是
$$
 \begin{aligned}
 |\tau_p|^2
 &=\sum_{a,b\ne0}\chi_p(a)\chi_p(b)\zeta^{a-b}\\
 &=\sum_{t\ne0}\chi_p(t)\sum_{b\ne0}\zeta^{(t-1)b}.
 \end{aligned}
$$
若 $t=1$，内和为 $p-1$。若 $t\ne1$，添加 $b=0$ 后成为所有 $p$ 次单位根的和零，所以原内和为 $-1$。因此
$$
 |\tau_p|^2=(p-1)-\sum_{t\ne0,\,t\ne1}\chi_p(t)
          =(p-1)+1=p .
$$
再用 $|\tau_p|^2=\chi_p(-1)\tau_p^2$，二次字符结果便得 (51.3)。证毕。

特别地 $\tau_p\ne0$，且它的稳定子在 (51.2) 下恰为平方子群。由 Galois 对应，
$\mathbb Q(\tau_p)=\mathbb Q(\sqrt{(-1)^{(p-1)/2}p})$ 是 $K$ 中唯一的二次子域：因 Galois 群循环，只有一个指数二的子群。这里不需要知道复数平方根的具体符号，平方关系已经完全确定对应子域。

## 51.3 模另一个素数的 Frobenius 运算

现在令 $\ell$ 为不同于 $p$ 的另一奇素数。需要在圆分整数环的显式子环
$$
 R=\mathbb Z[\zeta]\simeq\mathbb Z[T]/(\Phi_p(T))
$$
里使用模 $\ell$ 同余。此同构可由求值映射证明：若整数系数多项式在 $\zeta$ 处为零，由最小多项式 $\Phi_p$ 可知在有理系数环中能被它整除；因为 $\Phi_p$ 首一，整数系数带余除法已得到整数余式，而次数不足 $p-1$ 的余式不能非零地消失，所以余式为零。由首一性，$R$ 作为 $\mathbb Z$-模有基 $1,\zeta,\ldots,\zeta^{p-2}$。因此在 $R/\ell R$ 中，常数整数的同余仍恰是模 $\ell$，这点稍后在比较 $\pm1$ 时非常重要。

在特征 $\ell$ 的商环 $R/\ell R$ 中，Frobenius 的加法性给
$$
 \begin{aligned}
 \tau_p^\ell
 &\equiv\sum_{a=0}^{p-1}\chi_p(a)^\ell\zeta^{a\ell}\\
 &\equiv\sum_{a=0}^{p-1}\chi_p(a)\zeta^{a\ell}
 =\chi_p(\ell)\tau_p \pmod{\ell R}.
 \end{aligned}
 \tag{51.4}
$$
原因是 $\ell$ 为奇数，整数 $\chi_p(a)\in\{0,1,-1\}$ 的 $\ell$ 次幂不变；最后等号则是 (51.2) 已经证明的圆分共轭公式。整个论证不需要商环为域；Frobenius 加法性只要求特征 $\ell$。

另一方面，由 (51.3)，设 $\varepsilon_p=(-1)^{(p-1)/2}$，则在 $R$ 中
$$
 \tau_p^\ell=\tau_p(\varepsilon_p p)^{(\ell-1)/2}.
$$
两式结合给
$$
 \tau_p\big((\varepsilon_p p)^{(\ell-1)/2}
                    -\chi_p(\ell)\big)\equiv0\pmod{\ell R}.
$$
这里可以消去 $\tau_p$：它在 $R/\ell R$ 中的平方是 $\varepsilon_p p$，而该常数由于 $\ell\ne p$ 是单位，故 $\tau_p$ 也是单位（乘上 $\tau_p(\varepsilon_p p)^{-1}$ 即得一）。所以
$$
 (\varepsilon_p p)^{(\ell-1)/2}\equiv\chi_p(\ell)
                   \pmod{\ell R}.
$$
由 Euler 判别在模 $\ell$ 中成立，左边又同余于 $\chi_\ell(\varepsilon_p p)$。两边都是 $\pm1$，且整数同余在 $R/\ell R$ 中仍是模 $\ell$，而 $\ell$ 为奇素数，故两个符号实际相等：
$$
 \chi_p(\ell)=\chi_\ell(\varepsilon_p p).
 \tag{51.5}
$$

**定理（二次互反律）。** 对不同的奇素数 $p,\ell$，
$$
 \boxed{\left(\frac{\ell}{p}\right)\left(\frac{p}{\ell}\right)
 =(-1)^{(p-1)(\ell-1)/4}.}
 \tag{51.6}
$$
**证明。** 由 (51.5) 及字符乘法，
$\chi_p(\ell)=\chi_\ell(p)\chi_\ell((-1)^{(p-1)/2})$。再代入补充式 $\chi_\ell(-1)=(-1)^{(\ell-1)/2}$，两边乘以 $\chi_\ell(p)$ 并利用它的平方为一，即得 (51.6)。证毕。

例如 $p=3,\ell=7$ 都是模四的三，因此两个 Legendre 符号相反。模三的七等于一，是平方；模七的三不是平方（平方非零余数为 $1,2,4$），正好核对互反律的负号。

## 51.4 补充律：负一与二

前面已由循环乘法群直接证明 $\left(\frac{-1}{p}\right)=(-1)^{(p-1)/2}$。对二的符号，可以利用 Gauss 引理给出另一个短证明。

**Gauss 引理。** 固定与 $p$ 互素的整数 $a$，令 $m=(p-1)/2$。把 $a,2a,\ldots,ma$ 分别取为区间 $[-m,m]$ 内非零的唯一模 $p$ 整数代表，记其中负代表数为 $\nu$。则 $\chi_p(a)=(-1)^\nu$。

**证明。** 这些代表的绝对值属于 $1,\ldots,m$ 且互不相同：若有重复，便有 $ai\equiv\pm aj\pmod p$，于是 $i\equiv\pm j\pmod p$；在 $1\le i,j\le m$ 的范围内，只有正号且 $i=j$ 才可成立。故绝对值恰为 $1,\ldots,m$ 的排列。将原数与它们的有符号代表相乘得模 $p$ 同余
$$
 a^m m!\equiv(-1)^\nu m!\pmod p.
$$
$m!$ 与 $p$ 互素，约去后由 Euler 判别知 $a^m\equiv\chi_p(a)$，比较两个符号得结论。证毕。

对于 $a=2$，原正代表 $2j$ 处在 $2,\ldots,p-1$，当且仅当 $2j>p/2$ 才需减去 $p$ 变为负代表。所以 $\nu=m-\lfloor p/4\rfloor$。按 $p$ 的模八余数逐一取奇偶（$p=8k+1,8k+3,8k+5,8k+7$），得负代表数分别为偶、奇、奇、偶；而整数 $(p^2-1)/8$ 在这四种情形的奇偶恰同。因此
$$
 \boxed{\left(\frac2p\right)=(-1)^{(p^2-1)/8}.}
$$
结合二次互反律和乘法性，给定一个有理整数分子以及奇素数分母，便可用素因子分解、补充律和交换奇素数顺序逐步计算其二次剩余符号。

## 习题

<div data-mb-exercise="ch51-ex01">

取 $p=5$，写出 $\tau_p$ 的显式和，计算它经 $\sigma_2$ 与 $\sigma_4$ 的变换，并求 $\tau_p^2$。

</div>

<div data-mb-exercise="ch51-ex02">

证明在 $R/\ell R$ 中 $\tau_p$ 可逆，写出一个逆元表达式，并说明为何 $\ell=p$ 时不能在同样的推导中直接消去它。

</div>

<div data-mb-exercise="ch51-ex03">

计算 $\left(\frac{11}{7}\right)$ 与 $\left(\frac7{11}\right)$，用二次互反律及直接余数核对。

</div>

<div data-mb-exercise="ch51-ex04">

利用 Gauss 引理，对 $a=2,p=13$ 数出负代表个数，并用补充律公式核对符号。

</div>

<div data-mb-exercise="ch51-ex05">

利用 $\tau_{11}^2=-11$ 及 Galois 符号公式，解释 $\mathbb Q(\sqrt{-11})$ 为什么是 $\mathbb Q(\zeta_{11})$ 的唯一二次子域。

</div>
