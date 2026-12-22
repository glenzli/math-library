# 第二章　Hochschild 上同调与一阶形变

给每对输入的乘积添一个一次项之后，可以用上一章的两张表来检查结果：一张表记录搬动括号后留下的差，另一张表记录只换坐标便能造成的改动。前者把二元函数送到三元函数，后者把一元函数送到二元函数。要把这两张表合起来，首先要知道：只由换坐标产生的变化，为什么必定无法被结合律检验区分？

这个问题不限于一次修正。更高阶遇到的误差是三元函数，还要继续检验它是否满足一条四元等式。本章将这些运算写成一套连起来的微分，再用矩阵代数的例子说明：有时不仅能判断一阶改动能否消去，还能直接写出消去它的坐标修正。

## 2.1 从多线性映射到复形

本章起，$k$ 为任意域，$A$ 为有非零单位 $1$ 的结合 $k$-代数；上一章的实数例子对应 $k=\mathbb R$。以下 $\operatorname{Hom}$ 均在 $k$ 上。将 $C^n(A)=\operatorname{Hom}_k(A^{\otimes n},A)$ 视作 $n$ 元多线性函数空间，约定 $C^0(A)=A$（取 $A^{\otimes0}=k$），并令 $C^{-1}(A)=0$。

**定义 2.1（Hochschild 微分）。** 对 $f\in C^n(A)$，令
$$
\begin{aligned}
(\delta f)(a_1,\ldots,a_{n+1})
={}&a_1 f(a_2,\ldots,a_{n+1})\\
&+\sum_{i=1}^{n}(-1)^i f(a_1,\ldots,a_i a_{i+1},\ldots,a_{n+1})\\
&+(-1)^{n+1} f(a_1,\ldots,a_n)a_{n+1}.
\end{aligned}
$$
对零元函数 $b\in A$，该式是 $(\delta b)(a)=ab-ba$。特别地，对一元函数 $f$，有 $(\delta f)(a,b)=a f(b)-f(ab)+f(a)b$，正是上一章的坐标变化项。

**命题 2.2（连续两次微分为零）。** $\delta^2=0$。因此可以定义
$$
HH^n(A,A)=\ker(\delta:C^n\to C^{n+1})/\operatorname{im}(\delta:C^{n-1}\to C^n).
$$

**证明。** 将定义 2.1 的各项去掉符号，记为 $d_i^n:C^n\to C^{n+1}$，其中 $i=0$ 是左乘，$1\le i\le n$ 合并相邻输入，$i=n+1$ 是右乘。对 $0\le i<j\le n+2$，有
$$
d_j^{n+1}d_i^n=d_i^{n+1}d_{j-1}^n.
$$
这是同一对位置的两次合并。若两处不相邻，整理后送进 $f$ 的输入次序与合并后的块相同；若跨左右端，两边的共同值是左因子乘 $f$ 的值、再乘右因子。若两处相邻且在内部，唯一可能的差别是 $(ab)c$ 与 $a(bc)$；若在左端，则是 $(ab)f(\cdots)$ 与 $a(bf(\cdots))$，若在右端，则是 $(f(\cdots)a)b$ 与 $f(\cdots)(ab)$。这些都由结合律相等。对 $n=0$，同一比较把 $f$ 看成固定元素即可，包含 $(ab)f=a(bf)$、$(af)b=a(fb)$、$(fa)b=f(ab)$ 三种情况。

在 $\delta^2$ 的展开中，将外层编号大于内层编号的项 $d_j^{n+1}d_i^n$（$i<j$），与外层编号不大于内层编号的项 $d_i^{n+1}d_{j-1}^n$ 配对。这已分尽所有项：后者的任意外层 $i$、内层 $\ell\ge i$ 对应前者的 $j=\ell+1$。配对的两项取值相同，但符号分别为 $(-1)^{i+j}$ 与 $(-1)^{i+j-1}$，所以消去。这证明 $\delta^2=0$ 并保证上同调的商有定义。

例如 $\ker(\delta:C^0\to C^1)$ 恰为中心 $Z(A)$，所以 $HH^0(A,A)=Z(A)$。一元上链的余循环条件是 $f(ab)=a f(b)+f(a)b$，即导子律；边界由 $a\mapsto ab-ba$ 给出，是内导子组成的空间（取 $b$ 的负数可改用反号约定）。因此 $HH^1$ 是导子对内导子取商。

## 2.2 固定单位元以后，不必改变一阶答案

**定义 2.3（规范化上链）。** 当 $n>0$ 时，若 $f\in C^n(A)$ 在任一个输入等于 $1$ 时都取零，则称 $f$ 规范化，记这些映射组成 $C^n_{\mathrm{nor}}(A)$；约定 $C^0_{\mathrm{nor}}=A$。它们在 $\delta$ 下封闭。确实，$n=0$ 时 $(\delta b)(1)=0$；对 $n>0$，若第 $q$ 个输入是 $1$，除将它和相邻位置合并或吸收的两项外，其余项都把 $1$ 保留在 $f$ 的输入里而取零。两项分别由 $d_{q-1}^n,d_q^n$ 给出；在首尾，这把左乘或右乘也包含进去。去掉 $1$ 后两项相同、符号相反，故相消。记这套子复形的上同调为 $HH^n_{\mathrm{nor}}(A,A)$。

**定理 2.4（一阶形变的分类）。** 在 $D=k[\varepsilon]/(\varepsilon^2)$ 上固定 $A_D=A\otimes_k D$，要求乘法模 $\varepsilon$ 为原乘法，且旧 $1$ 仍为单位。等价只使用固定 $1$、模 $\varepsilon$ 为恒等的 $D$-线性代数同构。则形变等价类与 $HH^2_{\mathrm{nor}}(A,A)$ 一一对应。若不预先固定新单位，也可用普通 $HH^2(A,A)$ 表示一阶等价类；包含映射给出 $HH^2_{\mathrm{nor}}(A,A)\cong HH^2(A,A)$。

**证明。** 常量上的乘法唯一写作 $ab+\varepsilon\mu(a,b)$，再由双线性延拓。旧 $1$ 为单位恰要求 $\mu(1,a)=\mu(a,1)=0$；结合要求 $\delta\mu=0$，因为两种括号的一次差是 $-\delta\mu(a,b,c)$。由上一章的比较公式（其证明只用了双线性和 $\varepsilon^2=0$，对任意 $k$ 仍成立），$F=\operatorname{id}+\varepsilon f$ 从 $\mu$ 的乘法送到 $\nu$ 的乘法，当且仅当 $\mu-\nu=\delta f$。它固定 $1$ 当且仅当 $f(1)=0$，而所有这种形状的 $F$ 都可用 $\operatorname{id}-\varepsilon f$ 求逆。故等价类恰是规范化二余循环对规范化二边界取商。取消固定 $1$ 的要求，就移除 $\mu$ 和 $f$ 的规范化条件，同一公式给 $HH^2(A,A)$。

再证两个上同调确实一样。若 $\delta\mu=0$，令 $u=\mu(1,1)$；在 $(1,1,a)$ 和 $(a,1,1)$ 处分别代入，得到 $\mu(1,a)=ua$、$\mu(a,1)=au$。取一个线性 $f:A\to A$ 使 $f(1)=u$（将 $1$ 补成基即可）。那么 $(\delta f)(1,a)=ua$、$(\delta f)(a,1)=au$，故 $\mu-\delta f$ 是同一个类的规范化代表。若一个规范化二余循环是普通边界 $\delta f$，在 $(1,1)$ 处有 $0=(\delta f)(1,1)=f(1)$，所以它也是规范化边界。于是包含映射同时是满射和单射。我们在此只需、也只证明了二次上同调的这个比较。

这个分类区分了「线性方程的解」和「有实质变化的方向」：$Z^2_{\mathrm{nor}}=\ker(\delta|_{C^2_{\mathrm{nor}}})$ 是第一类，而扣除由换坐标产生的 $B^2_{\mathrm{nor}}$ 后才得到切空间。关于一般结合代数的一阶形变，见 [Bezrukavnikov–Ginzburg 对 Gerstenhaber 经典结论的说明](https://annals.math.princeton.edu/2007/166-2/p06)。

## 2.3 矩阵代数中，怎样直接构造抵消项

**命题 2.5（由一份张量收缩上链）。** 若 $A$ 有有限和 $\sum_\ell u_\ell\otimes v_\ell\in A\otimes_k A$ 满足
$$
\sum_\ell u_\ell v_\ell=1,\qquad
\sum_\ell a u_\ell\otimes v_\ell=\sum_\ell u_\ell\otimes v_\ell a\quad(a\in A),
$$
则 $HH^n(A,A)=HH^n_{\mathrm{nor}}(A,A)=0$ 对每个 $n\ge1$ 成立。

**证明。** 对 $n\ge1$ 定义 $h:C^n(A)\to C^{n-1}(A)$ 为
$$
(h f)(a_1,\ldots,a_{n-1})=\sum_\ell u_\ell f(v_\ell,a_1,\ldots,a_{n-1}).
$$
当 $n=1$ 时这给零次上链；当 $n\ge2$ 且 $f$ 规范化，$h f$ 也规范化，因为它的任一输入 $1$ 仍作为 $f$ 的一个输入。直接比较 $(\delta h f+h\delta f)(a_1,\ldots,a_n)$。$h\delta f$ 的第一项是 $\sum_\ell u_\ell v_\ell f(a_1,\ldots,a_n)=f(a_1,\ldots,a_n)$；它的第二项是 $-\sum_\ell u_\ell f(v_\ell a_1,a_2,\ldots,a_n)$，恰与 $\delta h f$ 的第一项 $a_1\sum_\ell u_\ell f(v_\ell,a_2,\ldots,a_n)$ 抵消，理由是张量的第二个条件。每个在原输入 $a_i,a_{i+1}$ 上的合并，在 $h\delta f$ 中因前面多了 $v_\ell$ 而用 $(-1)^{i+1}$，在 $\delta h f$ 中用 $(-1)^i$，故也抵消。两个右乘项的符号分别是 $(-1)^{n+1}$ 与 $(-1)^n$，最后亦抵消。因此 $\delta h+h\delta=\operatorname{id}$，这对普通及规范化上链都成立。若 $\delta f=0$，即有 $f=\delta(h f)$，故两种上同调在所述次数均为零。

**例题 2.6（矩阵的显式收缩）。** 设 $A=M_d(k)$，$d\ge1$。用矩阵单位 $E_{ij}$ 构造满足命题 2.5 条件的张量，并求一阶形变的切空间。

**解。** 取 $\sum_{i=1}^d E_{i1}\otimes E_{1i}$，其相乘和是 $\sum_i E_{ii}=1$。对任意矩阵单位 $a=E_{rs}$，分别计算
$$
\sum_i E_{rs}E_{i1}\otimes E_{1i}
=E_{r1}\otimes E_{1s}
=\sum_i E_{i1}\otimes E_{1i}E_{rs}.
$$
线性性将第二个条件推广到任意矩阵 $a$。于是任意规范化一阶余循环 $\mu$ 等于 $\delta(h\mu)$，其中 $(h\mu)(a)=\sum_i E_{i1}\mu(E_{1i},a)$。因此矩阵代数的一阶切空间为零；此证明未用除以 $d$，在任意特征中有效。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1**　设 $A=k[x]/(x^3)$。按特征是否为三，分别求 $HH^0(A,A)$ 与 $HH^1(A,A)$。请从导子在 $x$ 上的值出发，证明所有允许的值都给出一个导子。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2**　设 $A=k1\oplus W$，$1$ 为单位，$W^2=0$，且 $\dim_k W=d\ge2$。求规范化二余循环的形式与二边界，计算 $HH^2_{\mathrm{nor}}(A,A)$ 的维数。注意不能预先假定二余循环的值一定落在 $W$。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3**　设 $A=k^r$ 按分量相乘，$r\ge1$。找出命题 2.5 中的张量，并写出从规范化二余循环 $\mu$ 提取一个消去它的坐标修正 $f$ 的公式。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4**　设 $A=k[x]/(x^2)$。通过规范化上链在 $(x,\ldots,x)$ 上的值计算 $\delta$，并求每个 $n\ge1$ 的 $HH^n_{\mathrm{nor}}(A,A)$，分别考虑特征为二与不为二的情形。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5**　设 $E$ 是有限维 $k$-向量空间，给 $k\oplus E$ 取乘法 $(a,e)(b,e')=(ab,ae'+be)$。在标量扩张 $A\otimes_k(k\oplus E)$ 上考虑固定单位、模 $E$ 为原乘法的形变；等价要求模 $E$ 为恒等。证明这些形变的等价类自然对应到 $HH^2_{\mathrm{nor}}(A,A)\otimes_k E$。说明为何选取 $E$ 的基仅是计算方式，不改变对应。

</div>
