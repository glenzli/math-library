# 第七十一章　模紧算子如何决定全部可伴随算子

对一个无限列模，有限坐标投影不是在算子范数下趋于单位，却可以逼近每一个向量。对于一般 Hilbert 模，可能连方便的坐标基都不存在，能否仍然只通过模紧算子来恢复全部可伴随算子？本章不会假设模有标准基或可数生成，而是用内积生成的一类秩一算子建立稠密作用，再把紧算子代数上的双中心化子直接恢复成模上的算子。这也解释了为什么在有界范围内，严格收敛正好检测算子及其伴随在每个模向量上的行为。

## 71.1　模紧算子具有稠密作用

设 $\mathcal A$ 为非零含幺 $C^*$ 代数，$E$ 为非零 Hilbert $\mathcal A$ 模，记 $K=\mathcal K(E)$、$L=\mathcal L(E)$。由命题 68.3，$K$ 是 $L$ 的闭双边星理想。

**命题 71.1（紧算子作用稠密）。** $\operatorname{span}KE$ 在 $E$ 中范数稠密；若 $T\in L$ 满足 $TK=0$ 或 $KT=0$，则 $T=0$。

**证明。** 对 $x\in E$ 令 $a=\langle x,x\rangle$，$\varepsilon>0$。由连续函数演算，$a+\varepsilon1$ 可逆。计算
$$
\theta_{x,x}\bigl(x(a+\varepsilon1)^{-1}\bigr)
=xa(a+\varepsilon1)^{-1}.
$$
它与 $x$ 的差为 $x\varepsilon(a+\varepsilon1)^{-1}$。差的模范数平方等于
$$
\|\varepsilon^2 a(a+\varepsilon1)^{-2}\|
\le\sup_{t\ge0}\frac{\varepsilon^2 t}{(t+\varepsilon)^2}
=\frac{\varepsilon}{4},
$$
最后一步由 $(t-\varepsilon)^2\ge0$ 得出，等号在 $t=\varepsilon$。因此每个 $x$ 都是 $KE$ 中向量的极限。若 $TK=0$，则 $T$ 在稠密子空间 $\operatorname{span}KE$ 上为零，由有界性即为零；若 $KT=0$，取伴随改为 $T^*K=0$ 再应用前一结论。特别地，$K\ne0$，且是 $L$ 的本质理想。

由[第三十八章](38_approximate_identities_and_closed_ideals.md)，$K$ 有正收缩逼近单位 $(e_\lambda)_\lambda$。对 $x=k y$，$\|e_\lambda x-x\|\le\|e_\lambda k-k\|\|y\|\to0$；对这样的有限线性组合也成立。由于 $\|e_\lambda\|\le1$，稠密性把收敛推广到整个 $E$。即使 $E$ 没有可数生成性，也只需要一个逼近单位网，不需要宣称它是序列。

## 71.2　由双中心化子恢复模算子

[第四十一章](41_multiplier_algebras_and_extension_of_representations.md)证明了无幺 $C^*$ 代数的乘子代数可由双中心化子描述。具体到 $K$，其元素可表示为一对有界复线性映射 $l,r:K\to K$，满足
$$
l(kh)=l(k)h,\qquad r(kh)=kr(h),\qquad
k l(h)=r(k)h,
$$
并有乘子范数 $\|(l,r)\|=\|l\|=\|r\|$。

**定理 71.2（可伴随算子就是紧算子的乘子）。** 下面的映射为自然含幺等距星同构：
$$
L\longrightarrow M(K),\qquad
T\longmapsto (k\mapsto Tk,\ k\mapsto kT).
$$

**证明。** 双边理想性质保证映射的左右乘法落在 $K$，三条双中心化子恒等式由结合律成立。它保持乘法与伴随，且单位作用恒等。命题 71.1 给出单射。下面直接证明满射。

取乘子 $(l,r)$，令 $A_\lambda=l(e_\lambda)\in K$。它们的范数一致不超过 $\|l\|$。对 $k\in K,x\in E$，
$$
A_\lambda kx=l(e_\lambda k)x\longrightarrow l(k)x.
$$
因此在 $\operatorname{span}KE$ 上有逐向量极限，且这个极限与向量的有限和写法无关，因为每项 $A_\lambda$ 都是同一向量上的算子。通过一致范数界和稠密性，极限推广到整个 $E$；记作 $T$。它有界、范数不超过 $\|l\|$、右模线性，且 $Tk=l(k)$。

为检查 $T$ 有伴随，记共轭乘子的两侧映射
$$
l'(k)=r(k^*)^*,\qquad r'(k)=l(k^*)^*.
$$
它们也是双中心化子。由于 $e_\lambda=e_\lambda^*$，有 $A_\lambda^*=r'(e_\lambda)$。对 $k\in K$，
$$
r'(e_\lambda)k=e_\lambda l'(k)\longrightarrow l'(k)
$$
在范数下成立。因而 $A_\lambda^*$ 在 $\operatorname{span}KE$ 上逐向量收敛，并由一致界延拓到全 $E$ 的有界右模同态 $U$。在 $\langle A_\lambda x,y\rangle=\langle x,A_\lambda^*y\rangle$ 两边取范数极限得 $\langle Tx,y\rangle=\langle x,Uy\rangle$。所以 $T\in L$，且 $T^*=U$。

最后，对 $k,h\in K$ 有
$$
(kT)h=k l(h)=r(k)h.
$$
命题 71.1 应用于 $kT-r(k)$ 给出 $kT=r(k)$。这样确实实现了所给乘子的两个作用，而不是只实现左作用。由 $\|T\|\le\|l\|$ 和 $\|l\|\le\|T\|$（次乘性）知等距，满射得证。

这个证明并未在模上假设 Riesz 表示定理；伴随是由乘子的另一侧作用恢复的。若 $E=0$，两代数都为零，可将结论理解为零代数的同构。

## 71.3　严格收敛的向量判据

在等同 $L=M(K)$ 后，由[第四十二章](42_strict_topology_and_bounded_multiplier_limits.md)定义的严格收敛 $T_\lambda\to T$ 意味着对每个 $k\in K$，
$$
\|(T_\lambda-T)k\|\to0,\qquad
\|k(T_\lambda-T)\|\to0 .
$$

**定理 71.3（有界网的严格收敛）。** 设 $T_\lambda,T\in L$ 且 $\sup_\lambda\|T_\lambda\|<\infty$。则上述严格收敛等价于对每个 $x\in E$，
$$
\|(T_\lambda-T)x\|\longrightarrow0,\qquad
\|(T_\lambda^*-T^*)x\|\longrightarrow0.
$$

**证明。** 记 $R_\lambda=T_\lambda-T$，其范数有统一上界 $C$。若严格收敛，对于 $x=k y$ 有 $\|R_\lambda x\|\le\|R_\lambda k\|\|y\|\to0$；对伴随也有 $\|R_\lambda^*k\|=\|k^*R_\lambda\|\to0$。取有限线性组合并用统一范数界 $C$ 和命题 71.1 的稠密性推广到任意 $x$，得到两个逐向量收敛。

反之，利用秩一乘积公式，
$$
R_\lambda\theta_{x,y}=\theta_{R_\lambda x,y},
\qquad
\theta_{x,y}R_\lambda=\theta_{x,R_\lambda^*y}.
$$
每个这样的算子范数趋零，故对有限秩一线性组合成立；再用 $C$ 把两侧范数收敛分别推广至 $K$ 的每个元素。于是严格收敛成立。

因此任意正收缩逼近单位 $(e_\lambda)$ 不仅逐向量趋于模恒等，也严格趋于恒等。对上一章的 $H_{\mathcal A}$，有限坐标投影 $P_N$ 就提供了明确的严格逼近单位，而 $\|1-P_N\|=1$。相反若 $K$ 恰好有单位，则由稠密作用其单位就是 $L$ 的单位，严格收敛仅通过测试这一元素已推出范数收敛。

## 71.4　只看算子不够，必须同时看伴随

取 $E=\ell^2(\mathbb N)$、$\mathcal A=\mathbb C$，令 $S$ 为右移。$S^{*N}$ 对任意向量的范数趋于零，因为它只保留尾段坐标。但 $(S^{*N})^*=S^N$ 为等距算子，故对任意非零向量其范数不趋于零。虽然这是一列范数恒为一的算子，它并不严格收敛到零。例如 $p=\theta_{e_1,e_1}$，$\|pS^{*N}\|=1$，在 $e_{N+1}$ 上即达到一。这个单边的反例指出，严格收敛不仅要求算子有逐向量极限，也要求反向的伴随信息一同收敛。

## 习题

[查看本章题解](SOLUTIONS.md#第七十一章)

<div data-mb-exercise="ch71-ex01">

**练习 71.1（秩一自乘的范数）。** 对任意 $x\in E$，证明 $\|\theta_{x,x}\|=\|x\|^2$。提示：测试 $x$ 本身，并用 $\|\langle x,x\rangle^3\|$。

</div>

<div data-mb-exercise="ch71-ex02">

**练习 71.2（紧算子有单位的充要条件）。** 证明 $K$ 有单位当且仅当 $1_E\in K$，当且仅当 $K=L$。说明在标准有限列模和标准无限列模中的相反结论。

</div>

<div data-mb-exercise="ch71-ex03">

**练习 71.3（两边截断逼近一般乘子）。** 在 $H_{\mathcal A}$ 上任取 $T\in L$，证明 $P_NT P_N$ 严格趋于 $T$。若 $T=1_E$，是否范数收敛？

</div>

<div data-mb-exercise="ch71-ex04">

**练习 71.4（严格极限的乘法）。** 若 $T_\lambda\to T$、$U_\lambda\to U$ 均严格收敛，且两个网的范数均一致有界，证明 $T_\lambda U_\lambda\to TU$ 严格收敛（两网取同一有向指标集）。

</div>

<div data-mb-exercise="ch71-ex05">

**练习 71.5（向量作用不识别严格收敛）。** 在标准无限列模 $H_{\mathcal A}$ 上，令 $S$ 为右移。证明 $S^{*N}x\to0$ 对每个 $x$ 成立，但是 $S^{*N}$ 不严格趋零；写出一个统一的模紧测试算子和范数恒等式。此处不要求 $\mathcal A$ 为标量。

</div>
