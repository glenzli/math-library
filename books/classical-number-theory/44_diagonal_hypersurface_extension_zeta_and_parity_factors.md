# 第四十四章　对角超曲面的 zeta 因子：为什么有的放在分子，有的却放在分母

对角曲线的 zeta 分子由 Jacobi 和给出，但在更高维的对角超曲面上，同一种求和振幅未必仍出现在分子里。原因并不是定义发生了改变，而是每份 Gauss 和经过一次扩域时带有一个负号，乘积里的变量数决定了这些符号能否抵消。与此同时，射影空间的主项也不再只是两个数，而变为一串几何级数。把两个部分分开求形式指数，就可以同时得到所有扩域点数及有理 zeta 表达式，并直接看出哪个因子应该放在分子、哪个应该放在分母。乘法特征标的共轭配对还会判断有没有一个未成对的实因子。

## 44.1 对角超曲面全扩域点数

沿用[第43章的记号](43_diagonal_projective_hypersurface_counts_and_character_tuples.md)，定义底域超曲面 $H$、非平凡乘法特征标元组 $\mathcal I_{r,m}$ 及对应的 $\beta_{\boldsymbol\chi}$。设 $n\ge1$、$q=p^n$。底域的阶整除 $m$ 的乘法特征标经范数提升，恰好给出扩域的所有这类特征标；对底域系数 $a_i$，扩域特征标值为原值的 $n$ 次幂。

因此每个元组的扩域修正项由[Hasse–Davenport 提升定理](41_hasse_davenport_lifting_by_polynomial_euler_products.md)得到
$$
 \frac1{p^n}\prod_i\bigl[\bar\chi_i(a_i)^n(-1)^{n-1}\tau(\chi_i)^n\bigr]
 =(-1)^{r(n-1)}\beta_{\boldsymbol\chi}^{\,n}.
$$
左边的 $(-1)^{n-1}$ 在乘积中出现了 $r$ 次。令 $\alpha_{\boldsymbol\chi}=(-1)^r\beta_{\boldsymbol\chi}$，则修正项恰为 $(-1)^r\alpha_{\boldsymbol\chi}^n$。所以对全部扩域有
$$
 N_n:=\#H(\mathbb F_{p^n})
 =\sum_{j=0}^{r-2}p^{jn}
       +(-1)^r\sum_{\boldsymbol\chi\in\mathcal I_{r,m}}
                              \alpha_{\boldsymbol\chi}^n.
$$
各个倒根参数的模仍然由底域固定为 $p^{(r-2)/2}$，故对相同的几何级数主项，偏差界为 $B_r p^{n(r-2)/2}$。这里不需要更换底域计算这些参数。

## 44.2 zeta 中的分子、分母及整性

定义 $Z_H(T)=\exp(\sum_{n\ge1}N_n T^n/n)$ 和
$$
 P(T)=\prod_{\boldsymbol\chi\in\mathcal I_{r,m}}
                        (1-\alpha_{\boldsymbol\chi}T),\qquad
 D_0(T)=\prod_{j=0}^{r-2}(1-p^jT).
$$
对上节的点数公式逐项求形式指数，得到
$$
 Z_H(T)=
 \begin{cases}
 P(T)/D_0(T),&r\text{ 为奇数},\\
 1/(D_0(T)P(T)),&r\text{ 为偶数}.
 \end{cases}
$$
符号差异完全来自 Gauss 和提升的乘积符号。例如 $r=3$ 是射影曲线，修正项处在分子；$r=4$ 是射影曲面，修正项处在分母。这是未约分的统一表达式；若某个因子吻合主项因子，还可以在通常的有理式描述中合并或约去它们。

整性同样可以独立证明。和[曲线的 Frobenius 轨道论证](42_fermat_curve_zeta_numerators_from_jacobi_eigenvalues.md)一样，高维射影点在第 $n$ 次 Frobenius 作用下固定恰当且仅当归一化坐标属于 $\mathbb F_{p^n}$。记长度为 $d$ 的轨道数为 $b_d$，仍有 $N_n=\sum_{d\mid n}db_d$，因此 $Z_H(T)=\prod_d(1-T^d)^{-b_d}\in\mathbb Z[[T]]$，常数项为一。于是 $D_0(T)Z_H(T)$ 也具有整数系数和常数项一。当 $r$ 为奇数，它就是 $P$；当 $r$ 为偶数，它是 $1/P$，而任意常数项为一的整数形式级数取逆后仍是整数形式级数（用卷积逐项递推即可）。故两种情形都得到 $P(T)\in\mathbb Z[T]$。

## 44.3 共轭因子与可能的唯一固定元组

将每个 $\chi_i$ 同时取共轭产生另一个合法元组，而对应的 $\alpha$ 正好取共轭，因而两者乘积为 $p^{r-2}$。若一个元组在共轭操作下固定，则每个非平凡 $\chi_i$ 均等于自身的共轭，即均为唯一的二次特征标。这样的元组存在恰当且仅当 $m$ 为偶数且 $r$ 为偶数：前者保证二次特征标属于 $\mathcal X_m$，后者保证总积平凡。这时固定元组恰有一个，其参数为
$$
 \alpha_{\mathrm{fix}}=
 \chi_2((-1)^{r/2}a_1\cdots a_r)\,p^{(r-2)/2}.
$$
这是由 $\tau(\chi_2)^2=\chi_2(-1)p$ 代入公式直接得到的。除此以外的指标均两两配对，共轭因子构成实二次式。即使某些不同元组给出的数值恰好相同，也仍按指标的重数计入这个分子或分母多项式。

例如 $r=4,m=2$，当四个系数全为一时，唯一元组给 $\alpha=p$，故
$$
 N_n=1+2p^n+p^{2n}=(p^n+1)^2,\qquad
 Z_H(T)=1/((1-T)(1-pT)^2(1-p^2T)).
$$
若只把最后一个系数换成非平方，则 $\alpha=-p$，扩域点数变成 $1+p^n+p^{2n}+(-p)^n$。这两个模型在奇数扩张次数仍有区别，而偶数扩张次数时区别消失，正是固定因子符号所记录的信息。

## 习题

<div data-mb-exercise="ch44-ex01">

对 $r=4,m=2,p=7$，分别取系数全为一和最后一个系数为非平方元素，求两条 zeta 有理式及底域、二次扩域点数。

</div>

<div data-mb-exercise="ch44-ex02">

令 $r=3$，把系数取为 $(1,1,-t)$，用 $\alpha=(-1)^r\beta$ 的公式解释为何它与前文 Fermat 曲线的 $-\chi\eta(t)J(\chi,\eta)$ 记号一致。

</div>

<div data-mb-exercise="ch44-ex03">

设 $m=3,r=4$，四个系数都为一，$3\mid p-1$。证明六个存活元组都给 $\alpha=p$，从而求 $N_n$ 和 zeta 函数。

</div>

<div data-mb-exercise="ch44-ex04">

若 $r=5,m=2$，解释为何没有存活元组，并直接写出全部扩域点数及 zeta 表达式。

</div>

<div data-mb-exercise="ch44-ex05">

取 $r=4,m=4$、$4\mid p-1$，四个系数皆为一。求 $P(T)$ 的次数、固定元组的参数、剩余共轭对数及最高次系数（不必逐一求其他根）。

</div>
