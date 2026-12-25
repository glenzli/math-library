# 第三百三十九章　对称函数的 Plethysm 与 Schur 函子复合：怎样把一个表示的全部权重当成另一个 Schur 函数的字母？

Schur 函数之间的普通乘积对应对称群表示的诱导乘法，内乘对应同阶对称群的张量积。然而对称函数还有一种重要的复合：将一个 Schur 函数的特化权重列表作为另一个 Schur 函数的字母表，再取后者的值。这种运算称为 plethysm（复合代入）。它描述诸如「对称平方的外平方」「外平方的对称平方」这样的复合表示。虽然一般复合的 Schur 展开系数计算困难，但幂和变量给出一个非常直接的定义，也能让我们完整求出若干基本例子。

## 339.1 复合字母表与 Adams 替换

在有理系数的稳定对称函数环 $\Lambda_{\mathbb Q}$ 中工作。由[第 327 章](327_hall_inner_product_and_skew_schur_functions.md)，每个齐次次数的幂和单项式组成基，因而全部对称函数可视为 $p_1,p_2,\ldots$ 的多项式。

对正整数 $r$，定义 Adams 替换 $\psi_r:\Lambda_{\mathbb Q}\to\Lambda_{\mathbb Q}$ 为将每个 $p_k$ 替换成 $p_{rk}$ 的代数同态：
$$
 \psi_r(p_k)=p_{rk},\qquad \psi_r(1)=1.
$$
在具体字母表 $X=(x_1,x_2,\ldots)$ 上，它对应将每个字母取 $r$ 次幂，即 $\psi_r(g)(X)=g(x_1^r,x_2^r,\ldots)$。因此 $\psi_r\psi_s=\psi_{rs}$。

对任意对称函数 $f,g$，若 $f=F(p_1,p_2,\ldots)$，定义 plethysm 为
$$
 f[g]=F\big(\psi_1(g),\psi_2(g),\ldots\big).
 \tag{339.1}
$$
正是这种按幂和逐次替换，而不是把一般变量直接替换成单个数 $g(X)$，使复合能够记录一个新的字母表的全部幂和。特别地，
$$
 p_r[g]=\psi_r(g),\qquad p_1[g]=g,\qquad f[p_1]=f.
$$

如果 $g(X)=\sum_j y_j$ 本身是一个有限字母权重列表的和（每个权重 $y_j$ 是原变量的一个单项式，允许重复），则 $\psi_r(g)(X)=\sum_j y_j^r$，恰是新字母表的 $r$ 阶幂和。因此式 (339.1) 给
$$
 f[g](X)=f(y_1,y_2,\ldots).
 \tag{339.2}
$$
一般的有理系数对称函数不一定真的来自某个有限且重数非负的字母表，但幂和代数定义仍总是有意义；不能把形式代入一律解释成一个实际存在的正字母表。

如果 $f$、$g$ 分别为正次数 $a,b$ 的齐次函数，则 $f[g]$ 为次数 $ab$ 的齐次函数：一项 $p_{r_1}\cdots p_{r_k}$（此处 $\sum r_i=a$）替换后各因子次数变为 $br_i$，总次数为 $ab$。这与普通乘法的次数相加及 Kronecker 内乘的固定次数均不同。

## 339.2 复合的基本代数性质

固定内部函数 $g$，式 (339.1) 是外部函数 $f$ 上的代数同态。于是对任意 $f_1,f_2$，
$$
 (f_1+f_2)[g]=f_1[g]+f_2[g],\qquad
 (f_1f_2)[g]=f_1[g]f_2[g].
$$
但在内部函数上，除了单个幂和等特殊情形，复合一般并不满足线性。

**命题（结合律）。** 对任意三个对称函数，
$$
 (f[g])[h]=f[g[h]].
 \tag{339.3}
$$

**证明。** 固定 $g=G(p_1,p_2,\ldots)$。对任意 $r$，由定义及 Adams 替换相互交换并满足乘法下标关系，
$$
 \big(\psi_r(g)\big)[h]
 =G(\psi_r(h),\psi_{2r}(h),\ldots)
 =\psi_r\big(g[h]\big).
$$
若 $f=F(p_1,p_2,\ldots)$，则左侧 $(f[g])[h]$ 等于在 $F$ 中将第 $r$ 个幂和变量替换成 $(\psi_r g)[h]$；由刚证等式，这恰是替换成 $\psi_r(g[h])$，所得就是右侧 $f[g[h]]$。证毕。

又例如 $h_2=(p_1^2+p_2)/2$，所以
$$
 h_2[g+h]=h_2[g]+gh+h_2[h].
 \tag{339.4}
$$
这直接说明内部变元上的非线性：多出来的交叉项 $gh$ 正对应两个权重字母表分别各取一个元素的二次组合。

## 339.3 表示复合如何产生 plethysm

设 $V=\mathbb C^d$，并设 $W$ 为一个有限维 $GL(V)$ 的多项式表示，例如[第 334 章定义的 Schur 模](334_schur_weyl_duality_and_tensor_powers.md)。在可逆对角矩阵 $\operatorname{diag}(x_1,\ldots,x_d)$ 上，取 $W$ 的权重空间分解，令其字符为 $g(X)$。对这里考虑的多项式表示，这些权重是 $X$ 的单项式，连同维数重数组成一个有限权重字母表。特别地，若 $W=W_\mu$ 是形状 $\mu$ 的 Schur 模，则 $g=s_\mu$。

对大小为 $a$ 的划分 $\lambda$，定义以 $W$ 为底的 Schur 模
$$
 S_\lambda(W)=\operatorname{Hom}_{S_a}(V^\lambda,W^{\otimes a}).
$$
这里 $S_a$ 重排张量因子，对角矩阵在每份 $W$ 上同步作用，二者交换。正如第 334 章的张量幂迹公式，若 $y_1,\ldots,y_M$ 是一个对角矩阵在 $W$ 上的全部特征值（计重数），则 $S_\lambda(W)$ 在该矩阵处的字符为 $s_\lambda(y_1,\ldots,y_M)$。结合式 (339.2)，它恰是
$$
 \operatorname{char}\big(S_\lambda(W)\big)=s_\lambda[g].
 \tag{339.5}
$$
特别地，
$$
 \operatorname{char}\big(S_\lambda(S_\mu(V))\big)=s_\lambda[s_\mu].
$$
这里外层形状 $\lambda$ 决定在 $S_\mu(V)$ 这一表示的张量幂上采取哪一种 Schur 模分量，内层形状 $\mu$ 决定新字母表的权重。这解释了两个形状在复合运算中各自不同的角色。

若 $f=h_a=s_{(a)}$，外层为 $a$ 次对称幂；若 $f=e_a=s_{(1^a)}$，外层为 $a$ 次外幂。对任意实际权重列表 $g$，式 (339.5) 给
$$
 \begin{aligned}
 \operatorname{char}(\operatorname{Sym}^2 W)
 &=h_2[g]=\tfrac12(g^2+\psi_2(g)),\\
 \operatorname{char}(\bigwedge^2W)
 &=e_2[g]=\tfrac12(g^2-\psi_2(g)).
 \end{aligned}
 \tag{339.6}
$$
这两个式子也可直接从两个字母的无序选择看出：$g^2$ 计有序对；$\psi_2(g)$ 恰计两次选中同一个权重列表位置的情形。对称平方允许这些相同位置对，外平方则排除它们。若权重值相同却来自不同基位置，仍应按位置区分，不能把这些重复权重合为一个字母后忽略其重数。

## 339.4 双层二次复合的 Schur 展开

现在计算最简单的几个非平凡例子。利用
$$
 h_2=\tfrac12(p_1^2+p_2),\qquad e_2=\tfrac12(p_1^2-p_2),
$$
得到
$$
 \psi_2(h_2)=\tfrac12(p_2^2+p_4),\qquad
 \psi_2(e_2)=\tfrac12(p_2^2-p_4).
$$
[第 328 章的边带规则](328_murnaghan_nakayama_border_strip_rule.md)给
$$
 \begin{aligned}
 p_4&=s_{(4)}-s_{(3,1)}+s_{(2,1,1)}-s_{(1,1,1,1)},\\
 p_2^2&=s_{(4)}-s_{(3,1)}+2s_{(2,2)}
              -s_{(2,1,1)}+s_{(1,1,1,1)}.
 \end{aligned}
$$
因此
$$
 \begin{aligned}
 \psi_2(h_2)&=s_{(4)}-s_{(3,1)}+s_{(2,2)},\\
 \psi_2(e_2)&=s_{(2,2)}-s_{(2,1,1)}+s_{(1,1,1,1)}.
 \end{aligned}
$$
再由[第 155 章 Pieri 规则](155_pieri_rules_and_interlacing_strips.md)，
$$
 h_2^2=s_{(4)}+s_{(3,1)}+s_{(2,2)},\qquad
 e_2^2=s_{(2,2)}+s_{(2,1,1)}+s_{(1,1,1,1)}.
$$
通过式 (339.6) 把各平方与 Adams 替换分别相加、相减并除以二，得到
$$
 \begin{aligned}
 h_2[h_2]&=s_{(4)}+s_{(2,2)},&
 e_2[h_2]&=s_{(3,1)},\\
 h_2[e_2]&=s_{(2,2)}+s_{(1,1,1,1)},&
 e_2[e_2]&=s_{(2,1,1)}.
 \end{aligned}
 \tag{339.7}
$$

这四个公式描述了对称平方和外平方的四种复合。例如 $h_2[e_2]$ 与 $e_2[h_2]$ 明显不相等，给出 plethysm 不可交换的具体证据。它们的 Schur 展开都具有非负整数系数。下一章将证明任意两个 Schur 函数复合的 Schur 系数之所以非负整数，不是偶然由低次数展开造成的，而来自一个花环积群上的诱导表示。

## 习题

<div data-mb-exercise="ch339-ex01">

用幂和变量写出 $p_2[p_1+p_2]$ 与 $h_2[p_1+p_2]$。解释为什么前者关于内部的和保持线性而后者多出交叉项。

</div>

<div data-mb-exercise="ch339-ex02">

直接用式 (339.1) 把 $h_2[e_2]$ 与 $e_2[h_2]$ 展开到幂和基，并用第 328 章的边带展开说明这两个 Schur 结果为什么不相同。

</div>

<div data-mb-exercise="ch339-ex03">

令 $V=\mathbb C^3$，$W=\operatorname{Sym}^2V$。用维数公式求 $\dim\operatorname{Sym}^2W$，再利用式 (339.7) 的 $h_2[h_2]$ 分解及钩含量公式核对。

</div>

<div data-mb-exercise="ch339-ex04">

仍令 $V=\mathbb C^3$、$W=\operatorname{Sym}^2V$。求 $\dim\bigwedge^2W$，并用式 (339.7) 中 $e_2[h_2]$ 的 Schur 函数核对维数。

</div>

<div data-mb-exercise="ch339-ex05">

从 $h_2=(p_1^2+p_2)/2$ 推导式 (339.4)。若 $g,h$ 分别是真实表示 $U,W$ 的权重字符，解释等式中的三项对应 $\operatorname{Sym}^2(U\oplus W)$ 中的哪三个空间。

</div>
