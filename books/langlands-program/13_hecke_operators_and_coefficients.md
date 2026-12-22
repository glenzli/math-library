# 第十三章　Hecke 算子与系数乘法

在[第十二章](12_gaussian_theta_and_euler_factors.md)的练习 12.3 中，把函数沿 $z\mapsto(z+j)/p$ 平均，会留下原级数中下标被 $p$ 整除的项；再加上一个 $f(pz)$，便能写出素数幂处的系数递推。现在反过来问：能不能直接在模形式空间上定义这种操作？只做平均会把哪些变换从求和中漏掉？这可以通过一个有限的矩阵代表集合来回答。

## 13.1 行列式固定时，怎样选取代表

固定偶整数 $k\ge4$。记 $\Gamma=\mathrm{SL}_2(\mathbb Z)$；由[第九章](09_modular_weight_and_cusp_coordinate.md)定义 9.8，$M_k$ 是 $\Gamma$ 的权 $k$ 全纯模形式空间，$S_k\subseteq M_k$ 是常数项为零的尖点形式空间。记 $q=e^{2\pi iz}$。

**定义 13.1（正行列式矩阵的作用）。** 对任意实矩阵 $A=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ 且 $\det A>0$，以及全纯函数 $f:\mathbb H\to\mathbb C$，仍沿用
$$
(f|_kA)(z)=(cz+d)^{-k} f\!\left(\frac{az+b}{cz+d}\right).
$$
采用这个不含行列式因子的约定，后面的 Hecke 归一化会另行给出。由于 $c,d$ 不同时为零，$cz+d\ne0$；变换后的虚部为 $\det(A)\Im z/|cz+d|^2>0$，所以公式有定义。与第九章一样，若 $\det A,\det B>0$，矩阵乘法给出 $j(AB,z)=j(A,Bz)j(B,z)$，于是 $(f|_kA)|_kB=f|_k(AB)$。

**引理 13.2（整数矩阵的上三角代表）。** 对正整数 $n$，令 $\mathcal D_n=\{A\in M_2(\mathbb Z):\det A=n\}$。在 $\mathcal D_n$ 中，把相差一次左乘 $\Gamma$ 的矩阵视为等价。每个等价类有且只有一个代表
$$
A_{a,b,d}=\begin{pmatrix}a&b\\0&d\end{pmatrix},
\qquad a,d>0,\quad ad=n,\quad 0\le b<d.
$$
记这些代表组成的集合为 $\mathcal R_n$。

**证明。** 若第一列是 $(u,v)$，取 $a=\gcd(|u|,|v|)>0$，并找整数 $r,s$ 使 $ru+sv=a$。左乘行列式为 $1$ 的矩阵 $\begin{pmatrix}r&s\\-v/a&u/a\end{pmatrix}$，第一列变成 $(a,0)$。因行列式仍为 $n$，右下角等于 $d=n/a>0$。再左乘 $\begin{pmatrix}1&t\\0&1\end{pmatrix}$，右上角加 $td$，可以把它调整到 $0$ 至 $d-1$。

若两个这样的代表相差左乘 $\gamma\in\Gamma$，比较第一列，$\gamma$ 的左下角为零。两个对角元是整数且乘积为 $1$；左上角又是两个正数 $a'/a$，所以两者都是 $1$。于是 $a'=a,d'=d$，且 $b'-b$ 是 $d$ 的倍数；由范围得 $b'=b$。

**例题 13.3（$n=2$ 的三个代表）。** 当 $(a,d)=(2,1)$ 时只有 $b=0$；当 $(a,d)=(1,2)$ 时 $b=0,1$。这三个矩阵给出的分式变换分别是 $2z,z/2,(z+1)/2$。仅在后两个点上做平均，会遗漏 $2z$ 所对应的类。

## 13.2 完整求和为什么仍是模形式

**定义 13.4（Hecke 算子）。** 对 $f\in M_k$ 和正整数 $n$，先把 $T_nf$ 定义为上半平面上的全纯函数
$$
(T_n f)(z)=n^{k-1}\sum_{A\in\mathcal R_n}(f|_k A)(z)
=n^{k-1}\sum_{\substack{ad=n\\a,d>0}}d^{-k}\sum_{b=0}^{d-1}f\!\left(\frac{az+b}{d}\right).
$$
特别地 $T_1$ 为恒等算子。对素数 $p$，这个公式化为
$$
(T_p f)(z)=p^{k-1} f(pz)+\frac1p\sum_{b=0}^{p-1}f\!\left(\frac{z+b}{p}\right).
$$
本章采用全模群与平凡特征标。第十二章是 $\Gamma_0(4)$ 上带 $\chi_{-4}$ 的权 $1$ 例子，不能把它的系数因子直接搬到这里。

**定理 13.5（保持模性；Fourier 系数公式）。** 若 $f(z)=\sum_{m\ge0}a_m q^m\in M_k$，则 $T_nf$ 也属于 $M_k$，且对任意整数 $m\ge0$，
$$
[q^m]\,T_nf=\sum_{h\mid\gcd(m,n)}h^{k-1}a_{mn/h^2}.
$$
此处 $[q^m]$ 表示取 $q^m$ 的系数，$\gcd(0,n)=n$。所以 $T_n$ 把 $S_k$ 映到 $S_k$。当 $n=p$ 为素数时，正次项的公式为 $[q^m]T_pf=a_{pm}+p^{k-1}a_{m/p}$，约定 $p\nmid m$ 时 $a_{m/p}=0$。

**证明。** 首先固定 $\gamma\in\Gamma$。右乘 $\gamma$ 把 $\mathcal D_n$ 双射到自身，并保持左乘等价关系，所以也置换这些等价类。对每个 $A\in\mathcal R_n$，可以写成 $A\gamma=\gamma_A A'$，其中 $\gamma_A\in\Gamma$，$A'$ 为新的唯一代表。由右作用公式和 $f|_k\gamma_A=f$，有
$$
(T_nf)|_k\gamma=n^{k-1}\sum_{A\in\mathcal R_n}f|_k(A\gamma)
=n^{k-1}\sum_{A'\in\mathcal R_n}f|_k A'=T_nf.
$$
因此保持模形式的变换律。这里用到的是把整个有限集合重排；单个矩阵所给出的项不必满足变换律。

再检查尖点。把 $f$ 的 Fourier 展开代入定义 13.4。对固定的 $a,d,z$，各展开绝对收敛，而关于 $b$ 的和有限。指标 $\ell$ 对应的平移乘子之和 $\sum_{b=0}^{d-1}e^{2\pi i\ell b/d}$，在 $d\mid\ell$ 时为 $d$，否则为零。因此
$$
(T_nf)(z)=\sum_{ad=n}a^{k-1}\sum_{r\ge0}a_{dr}q^{ar}.
$$
每个内和是单位圆盘上的全纯幂级数：对 $|q|=u<1$，其绝对值由 $\sum_{r\ge0}|a_{dr}|u^{ar}$ 控制，这又是把原级数各项取模后在半径 $u^{a/d}<1$ 处的子和。于是 $T_nf$ 在 $q=0$ 全纯。取 $q^m$ 项，须有 $a\mid m$，此时 $r=m/a$，故该项使用原下标 $dr=mn/a^2$。这给出所列公式。若 $a_0=0$，新常数项也为零。

这里的归一化与 [William Stein，*Modular Forms: A Computational Approach*，第 2 章定义 2.26、命题 2.31](https://wstein.org/books/modform/modform/level_one.html#hecke-operators) 一致。矩阵代表与 $q$ 系数公式在上面分别证明，因此可以分别核对变换律和尖点条件。

## 13.3 互素乘法与素数幂递推

系数公式包含两种下标操作：一是从原级数抽取倍数下标，二是在新级数中把下标放大。它们的先后次序不同，正是素数幂递推出现附加项的原因。

**定义 13.6（两种系数操作）。** 对形式幂级数 $g(q)=\sum_{m\ge0}a_m q^m\in\mathbb C[[q]]$ 和正整数 $a,d$，定义
$$
U_dg(q)=\sum_{m\ge0}a_{dm}q^m,\qquad V_ag(q)=g(q^a).
$$
这些是系数逐项定义的线性算子，不需要先假定收敛。对 $M_k$ 的 $q$ 展开，定理 13.5 给出 $T_n=\sum_{ad=n}a^{k-1}V_a U_d$ 的系数表达。以后若在形式级数上写 $T_n$，指的就是这个表达，不声称任意形式级数是模形式。

**引理 13.7（交换抽取与放大）。** 对正整数 $d,b$，记 $h=\gcd(d,b)$，则
$$
U_dV_b=V_{b/h}U_{d/h}.
$$
并且 $U_dU_e=U_{de}$、$V_aV_b=V_{ab}$。

**证明。** 在左边找 $q^m$ 项，要从 $V_bg$ 的第 $dm$ 项取系数。它在 $b\nmid dm$ 时为零，否则为 $a_{dm/b}$。由于 $d/h$ 和 $b/h$ 互素，$b\mid dm$ 等价于 $b/h\mid m$；当 $m=(b/h)r$ 时，左边的系数为 $a_{(d/h)r}$，这正是右边。两个同类算子的恒等式直接按下标相乘得到。

**定理 13.8（Hecke 算子的基本关系）。** 在 $M_k$ 和 $S_k$ 上，若 $\gcd(m,n)=1$，则 $T_mT_n=T_{mn}$。若 $p$ 为素数且 $r\ge1$，则
$$
T_pT_{p^r}=T_{p^{r+1}}+p^{k-1}T_{p^{r-1}}.
$$
所有 $T_n$ 两两交换。

**证明。** 若 $m,n$ 互素，每个 $d\mid m$ 和 $b\mid n$ 都互素。将两个系数表达相乘，逐项有
$$
(V_aU_d)(V_bU_e)=V_{ab}U_{de}\qquad(ad=m,\ be=n).
$$
对应的权因子为 $(ab)^{k-1}$。因为 $m,n$ 互素，$ab$ 唯一遍历 $mn$ 的所有正因子，与它配对的 $de=mn/(ab)$ 也唯一。因此和为 $T_{mn}$。

在素数幂处写 $U=U_p$、$V=V_p$、$c=p^{k-1}$，则 $UV=1$，且
$$
T_{p^r}=\sum_{j=0}^r c^jV^j U^{r-j}.
$$
从左边乘 $T_p=U+cV$。$U$ 乘 $j=0$ 的项给出 $U^{r+1}$；$cV$ 所产生的 $r+1$ 项与它合在一起就是 $T_{p^{r+1}}$。最后，$U$ 乘 $j\ge1$ 的项给出 $\sum_{j=1}^r c^j V^{j-1}U^{r-j}=cT_{p^{r-1}}$。这里用的是 $UV=1$，不是反过来的 $VU=1$。

因此对每个 $p$，所有 $T_{p^r}$ 都是 $T_p$ 的多项式。不同素数处的 $T_p$ 由互素关系交换，而任意 $T_n$ 都是其各素数幂算子的乘积，故任意两个 $T_n$ 都交换。整个计算及等式先在系数层面成立，再由唯一的 $q$ 展开得到函数相等。

## 13.4 为什么格点 Eisenstein 级数是共同特征向量

不靠算出整个 Fourier 展开，也能找出一个被每个 $T_p$ 乘上标量的模形式。用[第十章](10_eisenstein_series_absolute_convergence.md)的记号，$\Lambda_z=\mathbb Zz+\mathbb Z$，$\mathcal G_k(\Lambda)=\sum_{\omega\in\Lambda\setminus\{0\}}\omega^{-k}$，$G_k(z)=\mathcal G_k(\Lambda_z)$。

**命题 13.9（Eisenstein 级数的素数特征值）。** 对每个素数 $p$，
$$
T_pG_k=(1+p^{k-1})G_k.
$$

**证明。** 对 $\mathcal R_p$ 中的 $A_{a,b,d}$，取子格子 $\Lambda'=\mathbb Z(az+b)+\mathbb Z d$。它恰为 $d\Lambda_{(az+b)/d}$，故由命题 10.6，$\mathcal G_k(\Lambda')=d^{-k}G_k((az+b)/d)$。下面说明这些 $\Lambda'$ 恰是全部指数为 $p$ 的子格子，其中指数指商群的元素个数。

任意指数为 $p$ 的子格子都含 $p\Lambda_z$，因为阶为 $p$ 的商群被 $p$ 消去。因此它在 $\Lambda_z/p\Lambda_z\simeq\mathbb F_p^2$ 中恰给出一条直线，反之每条直线的原像是这样的子格子。$a=p,d=1,b=0$ 对应由 $1$ 的类生成的直线；$a=1,d=p$、$0\le b<p$ 对应由 $z+b$ 的类生成的直线。前者在坐标 $(z,1)$ 下的第一坐标为零，后 $p$ 条直线的非零向量都可唯一缩放成 $(1,b)$，所以这些恰是全部 $p+1$ 条直线。

现在固定 $\omega\in\Lambda_z\setminus\{0\}$。若它的模 $p$ 类非零，它恰在一条直线上，所以在子格子和中出现一次；若 $\omega\in p\Lambda_z$，它在每个子格子中，出现 $p+1$ 次。各格点级数绝对收敛，且子格子数量有限，于是
$$
T_pG_k(z)=p^{k-1}\left(\mathcal G_k(\Lambda_z)+p\mathcal G_k(p\Lambda_z)\right)
=(1+p^{k-1})G_k(z),
$$
最后一步仍用命题 10.6 的缩放律。

**例题 13.10（权 $4$ 的几个特征值）。** $T_2G_4=9G_4$、$T_3G_4=28G_4$。互素关系于是给出 $T_6G_4=252G_4$；素数幂递推给出 $T_4G_4=(9^2-2^3)G_4=73G_4$。把 $9$ 直接平方会得到 $81$，这就是将互素关系误用到相同素数时的具体差错。对一般 $n$，定理 13.8 也表明各 $T_n$ 都把 $G_k$ 乘上标量；习题 13.5 将算出这个标量。[下一章](14_eigenforms_and_l_series.md)会反过来用这些标量读取一个模形式的 Fourier 系数。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1**　列出 $\mathcal R_4$ 中所有可能的 $(a,d)$ 及各对的 $b$ 范围。将 $\begin{pmatrix}6&5\\4&4\end{pmatrix}$ 化到其中一个代表，写出所用的左乘矩阵。$2I$ 是否也在 $\mathcal R_4$ 中？

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2**　权 $k=4$，在形式级数上取 $g(q)=1+q+2q^2+3q^3+4q^4+5q^5+6q^6$。求 $T_2g$ 从常数项到 $q^4$ 的系数。解释为什么 $q^4$ 项不为零，尽管 $g$ 没有 $q^8$ 项。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3**　用 $g(q)=q$ 说明 $U_pV_p=1$ 并不能推出 $V_pU_p=1$。把 $T_{p^2}$ 与 $T_{p^3}$ 写成 $T_p$ 的多项式；再直接对形式级数 $q$ 用第一条多项式恒等式核对结果。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4**　由定理 13.8 证明一般乘积公式
$$
T_mT_n=\sum_{d\mid\gcd(m,n)}d^{k-1}T_{mn/d^2}\qquad(m,n\ge1).
$$
提示：固定素数 $p$，先对 $0\le s\le r$ 证明 $T_{p^r}T_{p^s}=\sum_{j=0}^s p^{j(k-1)} T_{p^{r+s-2j}}$。把 $T_{12}T_{18}$ 写成右边的四项。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5**　证明 $T_nG_k=\left(\sum_{d\mid n}d^{k-1}\right)G_k$ 对任意正整数 $n$ 成立。用这个结果算出 $T_{12}$ 作用于 $G_6$ 的特征值。

</div>
