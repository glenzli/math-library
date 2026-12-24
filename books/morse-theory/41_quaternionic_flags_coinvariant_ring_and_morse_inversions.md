# 第四十一章　把四元数空间依次拆成有序直线，Morse 指标和整数杯积怎样互相核对

完整四元数旗可以看成一组有先后次序、彼此正交的四元数直线。我们既可以用一个迹高度从所有排列中数出 Morse 核心盘，也可以逐次从越来越小的四元数正交补中选一条线。这两种构造对同调秩的预测完全一致，但第二种还能给出整上同调环及积分。由于四元数的非交换性只存在于线性运算中，上同调变量的次数均是四，最终的整数多项式环关系与复完整旗的形式相同，实维数却整整翻倍。

## 41.1 完整四元数旗与迹高度

设 $\mathcal F_n(\mathbb H)$ 为有序正交分解 $\mathbb H^n=L_1\oplus\cdots\oplus L_n$，每个 $L_i$ 为右四元数线。给各线选单位向量组成酉四元数矩阵 $U$，其群记作 $\operatorname{Sp}(n)$。独立改变每列的单位右四元数相位不改变旗，所以 $\mathcal F_n(\mathbb H)=\operatorname{Sp}(n)/\operatorname{Sp}(1)^n$。群的切空间由斜 Hermitian 四元数矩阵给出：对角是纯虚四元数（各三维），每对非对角位置是一组四元数（各四维）。商掉对角方向后，旗的实维数为 $4\binom n2=2n(n-1)$，且为紧致光滑无边界流形。

固定 $\lambda_1<\cdots<\lambda_n$，$a_1>\cdots>a_n$ 皆为实数，并令 $A=\operatorname{diag}(\lambda_1,\ldots,\lambda_n)$，$W=\operatorname{diag}(a_1,\ldots,a_n)$。高度函数

$$
f([U])=\operatorname{Re}\operatorname{tr}(W U^*AU)
=\sum_{i=1}^n a_i\langle u_i,Au_i\rangle
$$

不随列相位变化，因为 Hermitian Rayleigh 商是实数。设 $B=U^*AU$；以 $Ue^{t\Omega}$ 为变化，其中 $\Omega^*=-\Omega$ 且对角取零。由[上一章](40_quaternionic_grassmannian_morse_and_projective_bundle.md)的实迹循环性，

$$
\left.\frac d{dt} f([Ue^{t\Omega}])\right|_{t=0}
=\operatorname{Re}\operatorname{tr}(W[B,\Omega])
=\operatorname{Re}\operatorname{tr}([W,B]\Omega).
$$

$[W,B]$ 为斜 Hermitian，且对角为零，故可取 $\Omega=[W,B]$；此时最后表达式为 $-\|[W,B]\|_{\mathrm F}^2$。临界条件等价于 $[W,B]=0$，互异实权重迫使 $B$ 对角，因而各 $L_i$ 都是坐标本征线。其顺序为一个排列 $\sigma\in S_n$。

## 41.2 四元数旋转给四倍逆序数

在临界旗处 $B=\operatorname{diag}(\lambda_{\sigma(1)},\ldots,\lambda_{\sigma(n)})$，展开 $e^{-t\Omega}Be^{t\Omega}$ 得二阶系数 $\frac12[[B,\Omega],\Omega]$。若只改变一对 $i<j$ 的方向，令 $\Omega_{ij}=q,\Omega_{ji}=-\overline q$；则第 $i,j$ 两列的线性混合以速度 $|q|$ 进行。逐项计算对角条目，任意 $\Omega$ 的 Hessian 为

$$
\operatorname{Hess}f(\Omega,\Omega)
=2\sum_{i<j}(a_i-a_j)(\lambda_{\sigma(j)}-\lambda_{\sigma(i)})|\Omega_{ij}|^2.
\tag{41.1}
$$

由于 $a_i-a_j>0$，一个块为负恰在 $\sigma(i)>\sigma(j)$ 时，而每个块四个实维度。因此函数为 Morse，且

$$
\boxed{\operatorname{ind}(\sigma)=4\,\operatorname{inv}(\sigma).}
\tag{41.2}
$$

可选择 $\lambda_i=i,a_i=(n+1)^{n-i}$，使这些临界值两两不同（不同排列在进制 $n+1$ 中各位都在 $1,\ldots,n$，表示唯一）。再用偶维附盘计数定理，整数同调自由，Poincaré 多项式为

$$
\sum_{\sigma\in S_n}t^{4\operatorname{inv}(\sigma)}
=\prod_{j=1}^n(1+t^4+\cdots+t^{4(j-1)}).
\tag{41.3}
$$

乘积式由把最大元素 $j$ 插入 $j-1$ 元排列任意位置时恰新添 $0$ 到 $j-1$ 个逆序得到。$n=3$ 时六个临界点分布于实指标 $0,4,4,8,8,12$。在下一节我们将不用这组 Betti 数推测杯积，而直接构造它。

## 41.3 逐次选线得到整数余不变式环

总空间上的各重言线仍记 $L_i$，定义 $x_i=c_2((L_i)_{\mathbb C})\in H^4(\mathcal F_n;\mathbb Z)$。从一点开始，第 $i$ 步在前 $i-1$ 条正交线的补丛中选一条线，该补丛四元数秩为 $n-i+1$，纤维为 $\mathbb HP^{n-i}$。使用上一章的射影丛公式，归纳得整上同调的一组模基

$$
x_1^{b_1}\cdots x_n^{b_n},\qquad
0\le b_i\le n-i.
\tag{41.4}
$$

各因子自由秩 $n-i+1$，故共有 $n!$ 个基元素，且生成整个环。每个次数的计数与 (41.3) 完全相符，不存在挠群。

由大丛 $\bigoplus_{i=1}^n L_i$ 平凡、四元数特征类的乘法公式，

$$
\prod_{i=1}^n(1+x_i z)=1.
$$

因而全部正次数的初等对称多项式 $e_j(x_1,\ldots,x_n)$ 为零，有自然满射

$$
R_n=\mathbb Z[x_1,\ldots,x_n]/(e_1,\ldots,e_n)
\longrightarrow H^*(\mathcal F_n(\mathbb H);\mathbb Z).
\tag{41.5}
$$

为了证明没有额外关系，我们在抽象商环内独立降幂。记 $h_m(x_1,\ldots,x_i)$ 为完全齐次对称多项式，即

$$
\sum_{m\ge0}h_m(x_1,\ldots,x_i)z^m=\prod_{j=1}^i(1-x_jz)^{-1}.
$$

在 $R_n[[z]]$ 中，全部 $e_j$ 为零也意味着 $\prod_{j=1}^n(1-x_jz)=1$。因此上式恰等于 $\prod_{j=i+1}^n(1-x_jz)$，一个次数至多 $n-i$ 的多项式。故 $h_{n-i+1}(x_1,\ldots,x_i)=0$。此式关于 $x_i$ 单首且最高幂为 $x_i^{n-i+1}$，系数只用前面的变量。于是从 $i=n$ 逐次回退到 $1$，可将任意多项式降成 (41.4) 的整数线性组合。再由满射 (41.5) 将这些组合送到已知自由基，得到其线性独立性。于是 (41.5) 为同构：

$$
\boxed{H^*(\mathcal F_n(\mathbb H);\mathbb Z)
\cong\mathbb Z[x_1,\ldots,x_n]/(e_1,\ldots,e_n),\qquad |x_i|=4.}
\tag{41.6}
$$

这也是关于排列作用的整数余不变式环（coinvariant ring）。商掉正次对称多项式产生的理想，并非把环取成对称不变量；两者含义不同。由于没有使用平均除以 $n!$ 的操作，该同构保留完整的整数信息。

## 41.4 Vandermonde 交错式怎样计算顶维积分

记普通多项式次数（每个 $x_i$ 计一）为 $N=\binom n2$，相应上同调次数为 $4N$。在逐次射影丛中，沿每个 $\mathbb HP^{n-i}$ 纤维选上章所约定的定向，使 $\int x_i^{n-i}=1$；四元数度量的结构群 $\operatorname{Sp}(r)$ 连通，故这样的定向可以在各纤维一致选择。迭代纤维积分给总空间定向，满足

$$
\int_{\mathcal F_n} x_1^{n-1}x_2^{n-2}\cdots x_n^0=1.
\tag{41.7}
$$

对普通次数为 $N$ 的齐次整数多项式 $F$，定义交错化

$$
\operatorname{Alt}(F)=\sum_{\sigma\in S_n}\operatorname{sgn}(\sigma)
F(x_{\sigma(1)},\ldots,x_{\sigma(n)}).
$$

令 $\Delta(x)=\prod_{i<j}(x_i-x_j)$。交错多项式在 $x_i=x_j$ 时为零（交换使符号取负而整数环无二挠），故可被每个 $x_i-x_j$ 整除。它们是整系数多项式 UFD 中互不相伴的素元，于是 $\Delta$ 整除交错式。因此低于次数 $N$ 的交错多项式必为零；次数恰 $N$ 时，商为一个整数常数。

特别地，对 $e_j G$ 且总次数 $N$、$j>0$，由 $e_j$ 对称，$\operatorname{Alt}(e_j G)=e_j\operatorname{Alt}(G)=0$，因为 $G$ 次数小于 $N$。故 $\operatorname{Alt}(F)/\Delta$ 只依赖在 (41.6) 的顶维类。又

$$
\operatorname{Alt}(x_1^{n-1}x_2^{n-2}\cdots x_n^0)
=\det(x_i^{n-j})_{i,j=1}^n
=\Delta(x).
$$

与 (41.7) 对照便得

$$
\boxed{\int_{\mathcal F_n}[F]=\frac{\operatorname{Alt}(F)}{\Delta(x)}.}
\tag{41.8}
$$

右边是整数常数，不是还需要为变量选数值的有理函数。直接取某些变量相等的数值会让分母变零，必须先在多项式环完成相消。

例如 $n=3$，关系给 $x_3=-x_1-x_2$、$x_2^2+x_1x_2+x_1^2=0$、$x_1^3=0$。顶维生成元为 $x_1^2x_2$；所以 $x_1x_2^2=-x_1^2x_2-x_1^3=-x_1^2x_2$，其积分为 $-1$。这也由交错式中交换前两个变量使 Vandermonde 变号得到。这里我们使用的是 $q_j=c_{2j}$ 的符号与迭代纤维定向；其他定向约定可能整体改变积分符号，但不会改变环关系。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 对 $\mathcal F_4(\mathbb H)$，计算实维数、Morse 临界点个数，以及指标 $8$ 的临界点个数。分别用插入最大元素的逆序计数和乘积多项式核对最后一个数。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 取 $n=3,\lambda=(1,2,3),a=(9,3,1)$，在排列 $\sigma=(3,1,2)$ 的临界旗处列出三个四元数块的 Hessian 系数，求实 Morse 指标。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 由初等对称关系推出 $n=3$ 时正文列出的三条降幂关系，并列出整上同调的一组基。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 在 $\mathcal F_3(\mathbb H)$ 上用环关系计算 $\int (x_1-x_2)^3$ 与 $\int x_1x_2x_3$，然后用交错式核对符号和零值。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 证明 $\int_{\mathcal F_n}\Delta=n!$，并说明为什么这不表示普通多项式的全部余不变式环需要除以 $n!$ 才能恢复整数信息。

</div>

[查看本章题解](SOLUTIONS.md#第四十一章)
