# 第二十四章　从 Hochschild 降边界到 Connes 升边界

前两章用同一条双模分解算出多项式环的 Hochschild 上同调；如果把取代数值的 Hom 换成张量，得到的同调记下的则是微分形式，而不是多重导子。还有一个方向相反的运算：把一条链的起点在圆周上轮换，再插入单位元，链的次数反而会增加一。它在微分形式上恰好变成外微分。不过这个结论依赖两处容易漏掉的细节：轮换的符号，以及同一份形式在所有轮换中被重复数了多少次。本章把这两处都写成可以逐项核对的公式，再用对角线的 Koszul 分解证明比较确实是同调同构。

## 24.1　标记起点的链与两个微分

令 $A$ 是域 $k$ 上的含幺代数，$A^e=A\otimes_k A^{\mathrm{op}}$，$\bar A=A/k1$。用 $a_0[a_1|\cdots|a_n]$ 记 $C_n=A\otimes_k\bar A^{\otimes n}$ 中的元素，方括号内的成分按模去 $k1$ 理解。令
$$
\begin{aligned}
b(a_0[a_1|\cdots|a_n])
={}&a_0a_1[a_2|\cdots|a_n]\\
&+\sum_{i=1}^{n-1}(-1)^i a_0[a_1|\cdots|a_i a_{i+1}|\cdots|a_n]\\
&+(-1)^n a_n a_0[a_1|\cdots|a_{n-1}].
\end{aligned}
\tag{24.1}
$$
$n=0$ 时取 $b=0$。这是第二十二章双模 bar 分解和右 $A^e$-模 $A$ 张量的正规化形式：右作用是 $z\cdot(u\otimes v^{\mathrm{op}})=vzu$，故末项绕回开头。正规化时把所有内部槽里有 $1$ 的张量商掉；合并该 $1$ 的两项互相抵消，其余项仍含内部 $1$，所以微分可降到商。双模层面保有分解，因为插入左端单位的增广收缩同样保持退化子复形；商后的每项 $A\otimes_k\bar A^{\otimes n}\otimes_k A$ 仍是自由双模。因此它真的计算 $HH_n(A)=\operatorname{Tor}^{A^e}_n(A,A)$，而不只是一个相似的公式。

**命题 24.1（Connes 的升次数算子）。** 定义
$$
B(a_0[a_1|\cdots|a_n])
 =\sum_{i=0}^{n}(-1)^{ni}\,1[a_i|\cdots|a_n|a_0|\cdots|a_{i-1}].
\tag{24.2}
$$
则 $B$ 在正规化链上良定义，并有 $B^2=0$ 与 $bB+Bb=0$。连同 $b^2=0$，这称为混合复形 $(C_\bullet,b,B)$。

**证明。** 回到未正规化的长度 $n+1$ 的元组。写 $d_i$ 为第 $i$ 个合并面，$d_n$ 是末项绕回的面；记 $\partial_i=(-1)^i d_i$，$b'=\sum_{i=0}^{n-1}\partial_i$。定义有符号右轮换 $t_n(a_0,\ldots,a_n)=(-1)^n(a_n,a_0,\ldots,a_{n-1})$，$N_n=1+t_n+\cdots+t_n^n$；令 $s_n$ 为前插 $1$。暂用 $B_n=(1-t_{n+1})s_nN_n$。直接轮换可见
$$
\partial_0t_n=\partial_n,\qquad
\partial_i t_n=t_{n-1}\partial_{i-1}\quad(1\le i\le n).
$$
由此加起来得 $b_n(1-t_n)=(1-t_{n-1})b'_n$。再算 $b'_nN_n$：当 $0\le i<n$，$0\le r\le n$ 时，$\partial_i t_n^r$ 在 $r\le i$ 时是 $t_{n-1}^r\partial_{i-r}$，在 $r>i$ 时是 $t_{n-1}^{r-1}\partial_{n+1+i-r}$。固定左边的轮换指数为 $j$，前一种遍历面标号 $0,\ldots,n-1-j$，后一种遍历 $n-j,\ldots,n$，所以两种合起恰为 $N_{n-1}b_n$。另外 $b'_{n+1}s_n+s_{n-1}b'_n=1$，因为第一个合并面取回原元组，后续各项与另一式消去；以及 $N_n(1-t_n)=(1-t_n)N_n=0$，因 $t_n^{n+1}=1$。

把这些等式代入，可见 $B_{n+1}B_n$ 的中间含有 $N_{n+1}(1-t_{n+1})=0$；又有
$$
b_{n+1}B_n
=(1-t_n)b'_{n+1}s_nN_n
=-(1-t_n)s_{n-1}N_{n-1}b_n=-B_{n-1}b_n .
$$
$n=0$ 时直接有 $b(1[a_0])=a_0-a_0=0$。正规化后，$t_{n+1}s_nN_n$ 的各项都把刚插入的 $1$ 放进内部槽，故为零；$s_nN_n$ 正是 (24.2) 的所有轮换和。原本有内部 $1$ 的元组在这一和的每项中仍有内部 $1$，故算子可降到商。$\square$

## 24.2　对角线分解读出微分形式

现在令 $A=k[x_1,\ldots,x_d]$，也允许再把指定的若干坐标变成可逆元。记 $\Omega^n=\bigwedge_A^n\Omega^1_{A/k}$，$d_{\mathrm{dR}}$ 为外微分。这里的 $d$ 同时是变量总数时只用作整数，微分始终写 $d_{\mathrm{dR}}$ 或在单个元素上写 $da$。

**定理 24.2（多项式型代数的混合 HKR 比较）。** 在特征零时，映射
$$
J_n:C_n\to\Omega^n,\qquad
a_0[a_1|\cdots|a_n]\longmapsto
  \frac{1}{n!}\,a_0\,da_1\wedge\cdots\wedge da_n
\tag{24.3}
$$
给混合复形 $(C_\bullet,b,B)\to(\Omega^\bullet,0,d_{\mathrm{dR}})$ 的映射，且对第一微分 $b$ 是拟同构。

**证明。** 内部常量的微分为零，故式子良定义。对 (24.1) 的每个内部合并用 Leibniz 法则展开。省掉 $da_j$ 的两项来源是它左右两个合并位置；标量可交换，剩余楔因子次序相同而系数符号相反。端点位置分别与首、末项抵消，所以 $Jb=0$。对 (24.2) 的第 $i$ 项，微分的楔积只是把 $(da_0,\ldots,da_n)$ 轮换 $i$ 步，符号为 $(-1)^{ni}$，恰抵消该项的符号。因此
$$
J_{n+1}B(a_0[a_1|\cdots|a_n])
 =\frac{n+1}{(n+1)!}\,da_0\wedge da_1\wedge\cdots\wedge da_n
 =d_{\mathrm{dR}}J_n(a_0[a_1|\cdots|a_n]).
$$

再证同调同构。[第二十三章](23_polynomial_hochschild_cohomology_via_koszul.md) 用左右坐标差的 Koszul 分解计算对角线，并给到 bar 分解的链映射：一个递增指标楔积送到所列坐标的反对称张量和。若倒置指定坐标，只需把双模分解沿两份指定坐标的开集局部化，正合性和对角线上的增广都保留。将比较映射再投到正规化 bar 分解，仍是两个自由分解间增广为恒等的链映射，故为链同伦等价。对两边和右 $A^e$-模 $A$ 张量保留同伦；Koszul 的差坐标在对角线上为零，故其张量后的微分为零。其 $n$ 次基向量在 $C_n$ 就是相应坐标的 $n!$ 项反对称和；施加 $J_n$ 后，每项楔积的符号和排列符号相消，恰还原相应的那一个有序坐标楔积。因这些楔积组成 $\Omega^n$ 的 $A$-基，得到所述拟同构。$\square$

这里得到的是这类代数的链级公式，不把它未经说明推广到有奇点的代数。即使在正特征，Koszul 比较仍给出坐标楔积所对应的 Hochschild 同调基；但 (24.3) 的分母不再总是可逆，所以不能沿用这条混合复形比较。可对读 [Hochschild–Kostant–Rosenberg，Differential Forms on Regular Affine Algebras](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/HKR62.pdf) 与 [Weibel，《An Introduction to Homological Algebra》§9.8](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/weibel-homv2.pdf#page=359)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 对 $A=k[x,y]$，算 $b(1[x|y])$ 与 $b(1[y|x])$，核对反对称差是循环。若特征为零，求这条循环经过 $J_2$ 的结果。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 在特征零的 $A=k[x,y]$ 中，算 $B(y[x])$，分别将两项送入 (24.3)。若不除以阶乘，结果与 $d_{\mathrm{dR}}(y\,dx)$ 相差多少？

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 取 $A=k[x,y]$，$k$ 为特征二的域。证明反对称链 $1[x|y]-1[y|x]$ 在 $HH_2(A)$ 中仍非零，但将其不归一地送入 $a_0\,da_1\wedge da_2$ 会得到零。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 若 $A=k[x,x^{-1}]$ 且特征为零，求 $B$ 所诱导的 $HH_0(A)\to HH_1(A)$ 对 $x^{-1}$ 的值；再判断 $x^{-1}dx$ 是否在此映射的像内。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 不用命题 24.1 的一般计算，直接在一条未正规化的二次元组 $(a,b,c)$ 上验证 $b'_2N_2=N_1b_2$。不要求 $A$ 交换；尤其要保留 $ca$ 的因子顺序。

</div>
