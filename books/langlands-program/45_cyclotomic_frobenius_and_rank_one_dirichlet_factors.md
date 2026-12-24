# 第四十五章　分圆域中的 Frobenius 为什么就是素数的剩余类

本书从二次互反开启数论的表示视角；第十五章考察素数在有限扩张中的 Frobenius 如何给出局部表示因子。前面主要以两个例子观察这种桥梁。现在回到一维角色所对应的基本阿贝尔扩张：分圆域。一个素数在其中分解成多少素理想、每个剩余域有多大，完全由该素数的剩余类在一个有限乘法群里的阶决定。我们将从分圆多项式不可约性开始直接证明这项结论，再对同一个有限群取一维复角色，解释算术侧 Frobenius 与经典 Dirichlet 级数局部因子的确切一致性。

## 45.1 从原始单位根建立 Galois 群

对正整数 $N$，取 $\zeta_N=e^{2\pi\mathrm i/N}$。定义分圆多项式
$$
\Phi_N(X)=\prod_{\substack{1\le a\le N\\\gcd(a,N)=1}}(X-\zeta_N^a),
$$
其次数为 Euler 函数 $\varphi(N)=|(\mathbb Z/N\mathbb Z)^\times|$。$X^N-1$ 的根按其乘法阶 $d\mid N$ 分类，得到 $X^N-1=\prod_{d\mid N}\Phi_d(X)$。从 $\Phi_1=X-1$ 出发归纳，所有 $\Phi_N$ 都是整数首一多项式：已知较小因子的乘积整系数且首一，对 $X^N-1$ 作首一多项式除法得到整系数商；在复系数中该商恰好为 $\Phi_N$ 且余数零。

**定理 45.1（分圆多项式不可约）。** 对 $N\ge1$，$\Phi_N$ 在 $\mathbb Q[X]$ 中不可约。

**证明。** $N=1$ 显然成立。设 $N>1$，令 $f$ 为某个包含原始根 $\zeta_N$ 的首一不可约因子，并写 $\Phi_N=fg$。由整数的 Gauss 引理，$f,g$ 都在 $\mathbb Z[X]$ 中且首一。若素数 $p\nmid N$，原始根 $\zeta_N^p$ 仍原始。假如它不是 $f$ 的根，便是 $g$ 的根，于是 $g(X^p)$ 在 $\zeta_N$ 上为零，故被 $\zeta_N$ 的最小多项式 $f$ 整除。首一除法表明这个整除也在 $\mathbb Z[X]$ 内成立。

降到 $\mathbb F_p[X]$，设横线为模 $p$ 的约化。由于特征为 $p$，$\overline g(X^p)=\overline g(X)^p$。所以 $\overline f$ 整除 $\overline g^p$；其次数非零且首项不消失，故某个不可约因子同时整除 $\overline f$ 与 $\overline g$。从而 $\overline\Phi_N=\overline f\,\overline g$ 有重复不可约因子。但它整除 $X^N-1$，后者的导数是 $NX^{N-1}$，因 $p\nmid N$ 与原多项式互素，故没有重复因子，矛盾。因此 $\zeta_N^p$ 仍为 $f$ 的根。

同一论证适用于任何属于 $f$ 的原始根：其最小多项式仍为 $f$，且升到 $p$ 次幂仍原始。每个与 $N$ 互素的正整数 $a$ 的素因子都不整除 $N$，从上一步逐次施加这些素数幂知 $\zeta_N^a$ 都属于 $f$ 的根。故 $f$ 已包含 $\Phi_N$ 的全部不同根，且二者首一，必相等。

**推论 45.2（分圆 Galois 群）。** 令 $K_N=\mathbb Q(\zeta_N)$，则
$$
\operatorname{Gal}(K_N/\mathbb Q)\simeq(\mathbb Z/N\mathbb Z)^\times,\qquad
a\longmapsto\sigma_a,\quad\sigma_a(\zeta_N)=\zeta_N^a .
\tag{45.1}
$$

**证明。** $K_N$ 是 $X^N-1$ 的分裂域，特征零使其可分，因此是 Galois 扩张。由定理 45.1，原始根 $\zeta_N^a$ 都是同一个最小多项式的根，决定一个 $\mathbb Q$ 嵌入；像为整个 $K_N$，因为 $a$ 模 $N$ 有乘法逆，$\zeta_N$ 也是该像中的幂。反过来任何自同构必须把 $\zeta_N$ 送到原始根，故尽在列举之中。复合对应剩余类的乘法，这给出群同构。特别地，这是一个阿贝尔扩张。

## 45.2 有限域上因子的长度取决于乘法阶

对固定素数 $p\nmid N$，定义 $f_p$ 为剩余类 $p\bmod N$ 在 $(\mathbb Z/N\mathbb Z)^\times$ 中的阶，即满足 $p^{f_p}\equiv1\bmod N$ 的最小正整数。

**定理 45.3（模素数的分圆分解）。** 若 $p\nmid N$，则 $\overline\Phi_N$ 在 $\mathbb F_p[X]$ 中分解为 $\varphi(N)/f_p$ 个互异的首一不可约因子，每个次数均为 $f_p$。

**证明。** 因 $X^N-1$ 在特征 $p$ 下无重根，其各个模 $p$ 分圆因子彼此根集不交。按 $N$ 的因子递推：$X^N-1$ 的根恰为阶整除 $N$ 的乘法群元素；较小因子的模 $p$ 根已对应其精确阶，因此 $\overline\Phi_N$ 的根恰为阶等于 $N$ 的元素。这一步避免预先假设复单位根的约化一定保持阶；平方无重性结合分因子恒等式已经给出它。

在有限域的代数闭包中，Frobenius 为 $\alpha\mapsto\alpha^p$。若 $\alpha$ 是阶 $N$ 的根，$\alpha^{p^k}=\alpha$ 当且仅当 $N\mid p^k-1$。故它的 Frobenius 轨道长度恰为 $f_p$。一个有限 Frobenius 轨道中全部元素的乘积多项式 $\prod_{\beta\in\mathcal O}(X-\beta)$ 的系数被 Frobenius 固定，所以属于 $\mathbb F_p[X]$；任何以其中一元素为根的 $\mathbb F_p$ 多项式都包含整个轨道为根。因此该轨道多项式就是最小多项式，次数为轨道长度。所有根分成这样的轨道，得到所称分解。

例如 $N=5$ 时 $\overline\Phi_5$ 有四个原始根的度数（按重数）。$p=2,3$ 在模五单位群中的阶为四，故两者各给一次四次不可约因子；$p=19\equiv-1\bmod5$，阶二，故给两个二次因子；$p=11\equiv1\bmod5$，阶一，故四根都在 $\mathbb F_{11}$ 中。这里不必先逐个求出这些有限域元素，也能判断分解类型。

## 45.3 从多项式分解到实际素理想分解

设 $\mathcal O_{K_N}$ 为分圆域整数环，$D=\mathbb Z[\zeta_N]\subset\mathcal O_{K_N}$ 为由原始根生成的满秩整数格。要把上节的因子解释为素理想，必须说明对 $p\nmid N$ 的约化没有漏掉更大的整数环信息。

**外部输入。** 使用代数数论中整数环是 Dedekind 环的标准结果，以及满秩整数格的判别式在更换基时按行列式平方缩放。特别地，对整数环的整基，$\operatorname{disc}(D)=[\mathcal O_{K_N}:D]^2\operatorname{disc}(\mathcal O_{K_N})$。下面只需要这条指数关系与整数环在有限素数上的基本素理想分解，不要求先证明全局等式 $\mathcal O_{K_N}=\mathbb Z[\zeta_N]$。

**定理 45.4（未分歧素数与 Frobenius）。** 若 $p\nmid N$，则 $p$ 在 $K_N$ 中不分歧，有 $\varphi(N)/f_p$ 个不同的素理想位于它上方，每个剩余域阶为 $p^{f_p}$。取算术 Frobenius 约定（剩余域元素取 $p$ 次幂），每个素理想的 Frobenius 在同构（45.1）下都为 $p\bmod N$。

**证明。** $D$ 的幂基由 $1,\zeta_N,\ldots,\zeta_N^{\varphi(N)-1}$ 组成，其判别式等于 $\Phi_N$ 的根差平方乘积带通常判别式符号。约化模 $p$ 后，所有 $\overline\Phi_N$ 的根互异，故该判别式模 $p$ 非零（等价地，由多项式与导数的 resultant 非零）。由外引指数关系可知 $p\nmid[\mathcal O_{K_N}:D]$。

因此 $D/pD$ 到 $\mathcal O_{K_N}/p\mathcal O_{K_N}$ 的自然映射是同构：商群 $\mathcal O_{K_N}/D$ 有有限阶且与 $p$ 互素，乘 $p$ 为自同构。若 $a\in D$ 同时为 $pb$、$b\in\mathcal O_{K_N}$，则 $p[b]=0$ 于商群，所以 $b\in D$，证明单射；乘 $p$ 的满射性同样使任意整数环元素减去某个 $p$ 倍后落在 $D$，证明满射。于是
$$
\mathcal O_{K_N}/p\mathcal O_{K_N}\simeq
\mathbb F_p[X]/(\overline\Phi_N(X))
\simeq\prod_{\nu=1}^{\varphi(N)/f_p}\mathbb F_{p^{f_p}} .
\tag{45.2}
$$
第二个同构由定理 45.3 和中国剩余定理得到。该商是域的乘积、没有非零幂零元，故在 Dedekind 环的素理想分解中各指数皆为一：$p$ 不分歧，且每个因子对应一个上方素理想，剩余域阶如式。

现在固定任一上方素理想 $\mathfrak P$。在幂基中，$\sigma_p$ 的作用为将 $\zeta_N$ 换成 $\zeta_N^p$，因而对 $D$ 中的任意整系数多项式值 $b(\zeta_N)$，有
$$
\sigma_p(b(\zeta_N))\equiv b(\zeta_N)^p\bmod\mathfrak P
$$
（系数经过模 $p$ 后取 $p$ 次幂不变）。由（45.2）第一步的约化同构，该同余推广到 $\mathcal O_{K_N}$ 中的任意元素。它说明 $\sigma_p$ 保持 $\mathfrak P$，且在剩余域上是取 $p$ 次幂的自同构。因为这里不分歧，惯性群平凡，诱导同一个剩余域自同构的分解群元素唯一；因此 $\sigma_p$ 正是算术 Frobenius。该计算与选的 $\mathfrak P$ 无关，所得结果也符合阿贝尔群中共轭作用平凡这一事实。

## 45.4 一维角色：古典的局部匹配

Dirichlet 角色 $\chi$ 模 $N$ 是 $(\mathbb Z/N\mathbb Z)^\times$ 的一维复表示；用零延拓到与 $N$ 不互素的整数。它按整数剩余类周期变化，且在全体正整数上完全乘法，因为若某因子不互素则积也不互素；互素时使用单位群的乘法。定义
$$
L(s,\chi)=\sum_{n\ge1}\frac{\chi(n)}{n^s},\qquad \operatorname{Re}s>1 .
$$
由于角色值的模至多一，级数绝对收敛。唯一素因数分解将有限素数集内的几何级数之积展开成对应正整数求和；随素数集穷尽所有素数，由绝对收敛取极限得到
$$
L(s,\chi)=\prod_{p\nmid N}(1-\chi(p)p^{-s})^{-1}.
\tag{45.3}
$$
对 $p\mid N$，零延拓给的因子为一，故省略。

用（45.1）把同一角色搬到 $G=\operatorname{Gal}(K_N/\mathbb Q)$，得到 $\rho_\chi$，即 $\rho_\chi(\sigma_a)=\chi(a)$。由定理 45.4，在 $p\nmid N$ 的未分歧处，$\rho_\chi(\operatorname{Frob}_p)=\chi(p)$，其一维 Artin 局部因子于是为
$$
\det(1-p^{-s}\rho_\chi(\operatorname{Frob}_p))^{-1}
=(1-\chi(p)p^{-s})^{-1}.
$$
这与（45.3）逐素数相匹配。在本章不计算 $p\mid N$ 的惯性与导子，也不把任意模数下零延拓的 Euler 乘积直接等同为完整 Artin L 函数；这里只证明去掉这些素数的局部因子一致。这是古典秩一互反在一个明确的分圆扩张上的计算，不是一般 Langlands 对应的证明。

可并读 [Romyar Sharifi 的域论与 Galois 理论讲义](https://math.ucla.edu/~sharifi/notes/algebra-ch06.html)、[Brian Conrad 的分圆域讲义](https://math.stanford.edu/~conrad/121Page/handouts/cyclotomic.pdf) 及 [代数数论讲义中 Galois theory and prime decomposition 一节](https://www.math.utoronto.ca/~ila/ANTBook.pdf)。下一章将把角色的 Euler 级数接回 Fourier 变换，解释其函数方程中的 Gamma 因子及模数。

## 习题

<div data-mb-exercise="ch45-ex01">

由 $X^6-1=\prod_{d\mid6}\Phi_d(X)$ 求 $\Phi_6$，并用原始六次单位根解释 $K_6=K_3$。说明 $\varphi(6)$ 与 $\varphi(3)$ 如何核对。

</div>

<div data-mb-exercise="ch45-ex02">

对 $N=8$，计算 $p=3,5,7,17$ 的阶 $f_p$，确定模素数分解中每个因子的次数与个数，并给出 $K_8$ 中相应素理想的剩余域阶。

</div>

<div data-mb-exercise="ch45-ex03">

取 $N=5,p=11$。在 $\mathbb F_{11}$ 中确认元素 $3$ 具有阶五，列出 $\overline\Phi_5$ 的四个根并给出其分裂因子；核对定理 45.3。

</div>

<div data-mb-exercise="ch45-ex04">

模五单位群由剩余类二生成。给一维角色 $\chi(2)=\mathrm i$，计算 $\chi$ 在 $1,2,3,4$ 上的值，并写出素数 $2,3,11,19$ 的未分歧 Euler 因子。

</div>

<div data-mb-exercise="ch45-ex05">

证明对于 $p\nmid N$，分圆域中一个素数完全分裂当且仅当 $p\equiv1\bmod N$；若 $\varphi(N)>1$，何时它只产生一个上方素理想？对于 $N=8$ 说明后一情况是否可能。

</div>
